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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008




public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows07488
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows08256
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P058

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0128 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-216689) 16777216, degreeTerms% "06993 1;06995 -\
    1;22017 -1;22472 -1;24396 -1;24448 -1;26276 -2;26419 -2;27181 -2;27281 -2;30699 -1;30744 -1;31\
    235 -1;31288 -1;32463 -1;32521 -1;33013 -1;33082 -1;33737 -2;33828 -2;34283 -2;34388 -2;34518 \
    -1;34590 -1;34632 -1;34682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06995 B08064.0;22017 B08064.95;22472 B08064.72;24396 B08064.86;24448 B08064.73;26276 B080\
      64.93;26419 B08064.115;27181 B08064.87;27281 B08064.75;26276 B08064.96;26419 B08064.116;\
      27181 B08064.88;27281 B08064.77;30699 B08064.94;30744 B08064.78;31235 B08064.89;31288 B0\
      8064.79;32463 B08064.17;32521 B08064.18;33013 B08064.19;33082 B08064.20;33737 B08064.21;\
      33828 B08064.22;34283 B08064.23;34388 B08064.24;33737 B08064.25;33828 B08064.26;34283 B0\
      8064.27;34388 B08064.28;34518 B08064.29;34590 B08064.30;34632 B08064.31;34682 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-197029) 67108864, degreeTerms% "06993 1;06994 -\
    1;25119 -1;25304 -1;25473 -1;25580 -1;28765 -2;28909 -2;29481 -2;29650 -2;31581 -1;31623 -1;31\
    979 -1;32028 -1;32463 -1;32521 -1;33013 -1;33082 -1;33737 -2;33828 -2;34283 -2;34388 -2;34518 \
    -1;34590 -1;34632 -1;34682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "06994 B08064.0;25119 B08064.1;25304 B08064.2;25473 B08064.109;25580 B08064.4;28765 B08064.5;28\
    909 B08064.6;29481 B08064.7;29650 B08064.8;28765 B08064.9;28909 B08064.10;29481 B08064.11;2965\
    0 B08064.12;31581 B08064.13;31623 B08064.14;31979 B08064.15;32028 B08064.16;32463 B08064.17;32\
    521 B08064.18;33013 B08064.19;33082 B08064.20;33737 B08064.21;33828 B08064.22;34283 B08064.23;\
    34388 B08064.24;33737 B08064.25;33828 B08064.26;34283 B08064.27;34388 B08064.28;34518 B08064.2\
    9;34590 B08064.30;34632 B08064.31;34682 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-426939) 16777216, degreeTerms% "03499 1;03502 -\
    1;07004 -1;08221 -1;10916 -2;11748 -2;14293 -1;14479 -1;13343 -1;14591 -1;15094 -2;15393 -2;15\
    693 -1;15792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03502 B08064.33;07004 B08064.49;08221 B08064.34;10916 B08064.97;11748 B08064.36;10916 B08064.9\
    8;11748 B08064.38;14293 B08064.52;14479 B08064.40;13343 B08064.53;14591 B08064.42;15094 B08064\
    .54;15393 B08064.44;15094 B08064.55;15393 B08064.46;15693 B08064.56;15792 B08064.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-884907) 67108864, degreeTerms% "03499 1;03506 -\
    1;06939 -1;08221 -1;10848 -2;11748 -2;14232 -1;14479 -1;13186 -1;14591 -1;14992 -2;15393 -2;15\
    630 -1;15792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03506 B08064.33;06939 B08064.0;08221 B08064.34;10848 B08064.35;11748 B08064.36;10848 B080\
      64.37;11748 B08064.38;14232 B08064.39;14479 B08064.40;13186 B08064.41;14591 B08064.42;14\
      992 B08064.43;15393 B08064.44;14992 B08064.45;15393 B08064.46;15630 B08064.120;15792 B08\
      064.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-638241) 33554432, degreeTerms% "03499 1;03501 -\
    1;08999 -1;10916 -1;10848 -1;11748 -1;13413 -1;14293 -1;14232 -1;14479 -1;13910 -1;15094 -1;14\
    992 -1;15393 -1;15442 -1;15693 -1;15630 -1;15792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03501 B08064.57;08999 B08064.58;10848 B08064.35;10916 B08064.97;11748 B08064.36;13413 B08064.1\
    11;14232 B08064.39;14293 B08064.52;14479 B08064.40;13910 B08064.60;14992 B08064.43;15094 B0806\
    4.54;15393 B08064.44;15442 B08064.112;15630 B08064.120;15693 B08064.56;15792 B08064.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-638241) 33554432, degreeTerms% "03499 1;03501 -\
    1;08999 -1;10916 -1;10848 -1;11748 -1;13413 -1;14293 -1;14232 -1;14479 -1;13910 -1;15094 -1;14\
    992 -1;15393 -1;15442 -1;15693 -1;15630 -1;15792 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03499 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-999353) 67108864, degreeTerms% "03499 1;03500 -\
    1;12059 -1;13343 -1;13186 -1;14591 -1;13910 -2;15094 -2;14992 -2;15393 -2;15442 -1;15693 -1;15\
    630 -1;15792 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03500 B08064.33;12059 B08064.62;13186 B08064.41;13343 B08064.53;14591 B08064.42;13910 B08064.6\
    0;14992 B08064.43;15094 B08064.54;15393 B08064.44;13910 B08064.63;14992 B08064.45;15094 B08064\
    .55;15393 B08064.46;15442 B08064.112;15630 B08064.120;15693 B08064.56;15792 B08064.119"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-573491) 67108864, degreeTerms% "06999 1;07004 -\
    1;16671 -1;17450 -1;18826 -2;19892 -2;23163 -1;23479 -1;22475 -1;24452 -1;26422 -2;27284 -2;30\
    746 -1;31290 -1;25306 -1;25582 -1;28912 -2;29653 -2;31625 -1;32030 -1;32522 -1;33083 -1;33829 \
    -2;34389 -2;34591 -1;34683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07004 B08064.0;16671 B08064.64;17450 B08064.65;18826 B08064.66;19892 B08064.67;18826 B080\
      64.68;19892 B08064.69;23163 B08064.70;23479 B08064.71;22475 B08064.72;24452 B08064.73;26\
      422 B08064.115;27284 B08064.75;26422 B08064.116;27284 B08064.77;30746 B08064.78;31290 B0\
      8064.79;25306 B08064.2;25582 B08064.4;28912 B08064.6;29653 B08064.8;28912 B08064.10;2965\
      3 B08064.12;31625 B08064.14;32030 B08064.16;32522 B08064.18;33083 B08064.20;33829 B08064\
      .22;34389 B08064.24;33829 B08064.26;34389 B08064.28;34591 B08064.30;34683 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (447649) 67108864, degreeTerms% "06999 1;0700\
    3 -1;17272 -1;17450 -1;19721 -2;19892 -2;23415 -1;23479 -1;24400 -1;24452 -1;27184 -2;2728\
    4 -2;31238 -1;31290 -1;25476 -1;25582 -1;29484 -2;29653 -2;31982 -1;32030 -1;33014 -1;3308\
    3 -1;34284 -2;34389 -2;34633 -1;34683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07003 B08064.0;17272 B08064.108;17450 B08064.65;19721 B08064.83;19892 B08064.67;19721 B08064.8\
    4;19892 B08064.69;23415 B08064.85;23479 B08064.71;24400 B08064.86;24452 B08064.73;27184 B08064\
    .87;27284 B08064.75;27184 B08064.88;27284 B08064.77;31238 B08064.89;31290 B08064.79;25476 B080\
    64.109;25582 B08064.4;29484 B08064.7;29653 B08064.8;29484 B08064.11;29653 B08064.12;31982 B080\
    64.15;32030 B08064.16;33014 B08064.19;33083 B08064.20;34284 B08064.23;34389 B08064.24;34284 B0\
    8064.27;34389 B08064.28;34633 B08064.31;34683 B08064.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (71815) 67108864, degreeTerms% "06999 1;0700\
    2 -1;18605 -1;18826 -1;19721 -1;19892 -1;22879 -1;23163 -1;23415 -1;23479 -1;26273 -1;2642\
    2 -1;27184 -1;27284 -1;30702 -1;30746 -1;31238 -1;31290 -1;28768 -1;28912 -1;29484 -1;2965\
    3 -1;31584 -1;31625 -1;31982 -1;32030 -1;33738 -1;33829 -1;34284 -1;34389 -1;34519 -1;3459\
    1 -1;34633 -1;34683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07002 B08064.90;18605 B08064.91;18826 B08064.66;19721 B08064.83;19892 B08064.67;22879 B08064.9\
    2;23163 B08064.70;23415 B08064.85;23479 B08064.71;26273 B08064.93;26422 B08064.115;27184 B0806\
    4.87;27284 B08064.75;30702 B08064.94;30746 B08064.78;31238 B08064.89;31290 B08064.79;28768 B08\
    064.5;28912 B08064.6;29484 B08064.7;29653 B08064.8;31584 B08064.13;31625 B08064.14;31982 B0806\
    4.15;32030 B08064.16;33738 B08064.21;33829 B08064.22;34284 B08064.23;34389 B08064.24;34519 B08\
    064.29;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (71815) 67108864, degreeTerms% "06999 1;0700\
    2 -1;18605 -1;18826 -1;19721 -1;19892 -1;22879 -1;23163 -1;23415 -1;23479 -1;26273 -1;2642\
    2 -1;27184 -1;27284 -1;30702 -1;30746 -1;31238 -1;31290 -1;28768 -1;28912 -1;29484 -1;2965\
    3 -1;31584 -1;31625 -1;31982 -1;32030 -1;33738 -1;33829 -1;34284 -1;34389 -1;34519 -1;3459\
    1 -1;34633 -1;34683 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (89745) 33554432, degreeTerms% "06999 1;0700\
    1 -1;22020 -1;22475 -1;24400 -1;24452 -1;26273 -2;26422 -2;27184 -2;27284 -2;30702 -1;3074\
    6 -1;31238 -1;31290 -1;32464 -1;32522 -1;33014 -1;33083 -1;33738 -2;33829 -2;34284 -2;3438\
    9 -2;34519 -1;34591 -1;34633 -1;34683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07001 B08064.0;22020 B08064.95;22475 B08064.72;24400 B08064.86;24452 B08064.73;26273 B080\
      64.93;26422 B08064.115;27184 B08064.87;27284 B08064.75;26273 B08064.96;26422 B08064.116;\
      27184 B08064.88;27284 B08064.77;30702 B08064.94;30746 B08064.78;31238 B08064.89;31290 B0\
      8064.79;32464 B08064.17;32522 B08064.18;33014 B08064.19;33083 B08064.20;33738 B08064.21;\
      33829 B08064.22;34284 B08064.23;34389 B08064.24;33738 B08064.25;33829 B08064.26;34284 B0\
      8064.27;34389 B08064.28;34519 B08064.29;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06999 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-393763) 33554432, degreeTerms% "06999 1;07000 \
    -1;25121 -1;25306 -1;25476 -1;25582 -1;28768 -2;28912 -2;29484 -2;29653 -2;31584 -1;31625 -1;3\
    1982 -1;32030 -1;32464 -1;32522 -1;33014 -1;33083 -1;33738 -2;33829 -2;34284 -2;34389 -2;3451\
    9 -1;34591 -1;34633 -1;34683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07000 B08064.0;25121 B08064.1;25306 B08064.2;25476 B08064.109;25582 B08064.4;28768 B08064.5;28\
    912 B08064.6;29484 B08064.7;29653 B08064.8;28768 B08064.9;28912 B08064.10;29484 B08064.11;2965\
    3 B08064.12;31584 B08064.13;31625 B08064.14;31982 B08064.15;32030 B08064.16;32464 B08064.17;32\
    522 B08064.18;33014 B08064.19;33083 B08064.20;33738 B08064.21;33829 B08064.22;34284 B08064.23;\
    34389 B08064.24;33738 B08064.25;33829 B08064.26;34284 B08064.27;34389 B08064.28;34519 B08064.2\
    9;34591 B08064.30;34633 B08064.31;34683 B08064.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-434351) 67108864, degreeTerms% "03515 1;03518 \
    -1;07010 -1;08226 -1;10897 -2;11755 -2;14306 -1;14485 -1;13388 -1;14596 -1;15108 -2;15417 -2;1\
    5698 -1;15797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03518 B08064.33;07010 B08064.49;08226 B08064.34;10897 B08064.97;11755 B08064.36;10897 B08064.9\
    8;11755 B08064.38;14306 B08064.52;14485 B08064.40;13388 B08064.53;14596 B08064.99;15108 B08064\
    .100;15417 B08064.44;15108 B08064.101;15417 B08064.46;15698 B08064.56;15797 B08064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-305527) 16777216, degreeTerms% "03515 1;03519 \
    -1;07009 -1;08226 -1;10895 -2;11755 -2;14305 -1;14485 -1;13386 -1;14596 -1;15106 -2;15417 -2;1\
    5697 -1;15797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03519 B08064.33;07009 B08064.0;08226 B08064.34;10895 B08064.35;11755 B08064.36;10895 B080\
      64.37;11755 B08064.38;14305 B08064.39;14485 B08064.40;13386 B08064.41;14596 B08064.99;15\
      106 B08064.43;15417 B08064.44;15106 B08064.45;15417 B08064.46;15697 B08064.120;15797 B08\
      064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-223881) 67108864, degreeTerms% "03515 1;03517 \
    -1;08974 -1;10897 -1;10895 -1;11755 -1;13392 -1;14306 -1;14305 -1;14485 -1;13898 -1;15108 -1;1\
    5106 -1;15417 -1;15424 -1;15698 -1;15697 -1;15797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03517 B08064.57;08974 B08064.58;10895 B08064.35;10897 B08064.97;11755 B08064.36;13392 B08064.1\
    11;14305 B08064.39;14306 B08064.52;14485 B08064.40;13898 B08064.60;15106 B08064.43;15108 B0806\
    4.100;15417 B08064.44;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-223881) 67108864, degreeTerms% "03515 1;03517 -\
    1;08974 -1;10897 -1;10895 -1;11755 -1;13392 -1;14306 -1;14305 -1;14485 -1;13898 -1;15108 -1;15\
    106 -1;15417 -1;15424 -1;15698 -1;15697 -1;15797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03517 B08064.57;08974 B08064.58;10895 B08064.35;10897 B08064.97;11755 B08064.36;13392 B08064.1\
    11;14305 B08064.39;14306 B08064.52;14485 B08064.40;13898 B08064.60;15106 B08064.43;15108 B0806\
    4.100;15417 B08064.44;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03515 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-980429) 67108864, degreeTerms% "03515 1;03516 -\
    1;12135 -1;13388 -1;13386 -1;14596 -1;13898 -2;15108 -2;15106 -2;15417 -2;15424 -1;15698 -1;15\
    697 -1;15797 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03516 B08064.33;12135 B08064.62;13386 B08064.41;13388 B08064.53;14596 B08064.99;13898 B08064.6\
    0;15106 B08064.43;15108 B08064.100;15417 B08064.44;13898 B08064.63;15106 B08064.45;15108 B0806\
    4.101;15417 B08064.46;15424 B08064.112;15697 B08064.120;15698 B08064.56;15797 B08064.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-982201) 67108864, degreeTerms% "07005 1;07010 -\
    1;16672 -1;17451 -1;18823 -2;19893 -2;23165 -1;23480 -1;22482 -1;24453 -1;26424 -2;27288 -2;30\
    747 -1;31291 -1;25309 -1;25585 -1;28918 -2;29659 -2;31626 -1;32031 -1;32523 -1;33084 -1;33830 \
    -2;34390 -2;34592 -1;34684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07010 B08064.0;16672 B08064.64;17451 B08064.65;18823 B08064.66;19893 B08064.67;18823 B080\
      64.68;19893 B08064.69;23165 B08064.70;23480 B08064.71;22482 B08064.72;24453 B08064.117;2\
      6424 B08064.74;27288 B08064.75;26424 B08064.76;27288 B08064.77;30747 B08064.78;31291 B08\
      064.79;25309 B08064.2;25585 B08064.4;28918 B08064.6;29659 B08064.8;28918 B08064.10;2965\
      9 B08064.12;31626 B08064.14;32031 B08064.16;32523 B08064.18;33084 B08064.20;33830 B08064\
      .22;34390 B08064.24;33830 B08064.26;34390 B08064.28;34592 B08064.30;34684 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-121) 4096, degreeTerms% "07005 1;07009 -1;1\
    7276 -1;17451 -1;19723 -2;19893 -2;23417 -1;23480 -1;24411 -1;24453 -1;27193 -2;27288 -2;3\
    1245 -1;31291 -1;25479 -1;25585 -1;29490 -2;29659 -2;31989 -1;32031 -1;33015 -1;33084 -1;3\
    4285 -2;34390 -2;34634 -1;34684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07009 B08064.0;17276 B08064.82;17451 B08064.65;19723 B08064.83;19893 B08064.67;19723 B080\
      64.84;19893 B08064.69;23417 B08064.85;23480 B08064.71;24411 B08064.86;24453 B08064.117;2\
      7193 B08064.87;27288 B08064.75;27193 B08064.88;27288 B08064.77;31245 B08064.89;31291 B08\
      064.79;25479 B08064.3;25585 B08064.4;29490 B08064.7;29659 B08064.8;29490 B08064.11;2965\
      9 B08064.12;31989 B08064.15;32031 B08064.16;33015 B08064.19;33084 B08064.20;34285 B08064\
      .23;34390 B08064.24;34285 B08064.27;34390 B08064.28;34634 B08064.31;34684 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-352221) 33554432, degreeTerms% "07005 1;07008 -\
    1;18602 -1;18823 -1;19723 -1;19893 -1;22881 -1;23165 -1;23417 -1;23480 -1;26272 -1;26424 -1;27\
    193 -1;27288 -1;30709 -1;30747 -1;31245 -1;31291 -1;28774 -1;28918 -1;29490 -1;29659 -1;31591 \
    -1;31626 -1;31989 -1;32031 -1;33739 -1;33830 -1;34285 -1;34390 -1;34520 -1;34592 -1;34634 -1;3\
    4684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07008 B08064.90;18602 B08064.91;18823 B08064.66;19723 B08064.83;19893 B08064.67;22881 B08064.9\
    2;23165 B08064.70;23417 B08064.85;23480 B08064.71;26272 B08064.93;26424 B08064.74;27193 B08064\
    .87;27288 B08064.75;30709 B08064.94;30747 B08064.78;31245 B08064.89;31291 B08064.79;28774 B080\
    64.5;28918 B08064.6;29490 B08064.7;29659 B08064.8;31591 B08064.13;31626 B08064.14;31989 B08064\
    .15;32031 B08064.16;33739 B08064.21;33830 B08064.22;34285 B08064.23;34390 B08064.24;34520 B080\
    64.29;34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-352221) 33554432, degreeTerms% "07005 1;07008 -\
    1;18602 -1;18823 -1;19723 -1;19893 -1;22881 -1;23165 -1;23417 -1;23480 -1;26272 -1;26424 -1;27\
    193 -1;27288 -1;30709 -1;30747 -1;31245 -1;31291 -1;28774 -1;28918 -1;29490 -1;29659 -1;31591 \
    -1;31626 -1;31989 -1;32031 -1;33739 -1;33830 -1;34285 -1;34390 -1;34520 -1;34592 -1;34634 -1;3\
    4684 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1126887) 67108864, degreeTerms% "07005 1;07007 \
    -1;22027 -1;22482 -1;24411 -1;24453 -1;26272 -2;26424 -2;27193 -2;27288 -2;30709 -1;30747 -1;3\
    1245 -1;31291 -1;32465 -1;32523 -1;33015 -1;33084 -1;33739 -2;33830 -2;34285 -2;34390 -2;3452\
    0 -1;34592 -1;34634 -1;34684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07007 B08064.0;22027 B08064.95;22482 B08064.72;24411 B08064.86;24453 B08064.117;26272 B08064.9\
    3;26424 B08064.74;27193 B08064.87;27288 B08064.75;26272 B08064.96;26424 B08064.76;27193 B08064\
    .88;27288 B08064.77;30709 B08064.94;30747 B08064.78;31245 B08064.89;31291 B08064.79;32465 B080\
    64.17;32523 B08064.18;33015 B08064.19;33084 B08064.20;33739 B08064.21;33830 B08064.22;34285 B0\
    8064.23;34390 B08064.24;33739 B08064.25;33830 B08064.26;34285 B08064.27;34390 B08064.28;34520 \
    B08064.29;34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07005 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-6911) 524288, degreeTerms% "07005 1;07006 -1;25\
    124 -1;25309 -1;25479 -1;25585 -1;28774 -2;28918 -2;29490 -2;29659 -2;31591 -1;31626 -1;31989 \
    -1;32031 -1;32465 -1;32523 -1;33015 -1;33084 -1;33739 -2;33830 -2;34285 -2;34390 -2;34520 -1;3\
    4592 -1;34634 -1;34684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07006 B08064.0;25124 B08064.1;25309 B08064.2;25479 B08064.3;25585 B08064.4;28774 B08064.5;2891\
    8 B08064.6;29490 B08064.7;29659 B08064.8;28774 B08064.9;28918 B08064.10;29490 B08064.11;29659 \
    B08064.12;31591 B08064.13;31626 B08064.14;31989 B08064.15;32031 B08064.16;32465 B08064.17;3252\
    3 B08064.18;33015 B08064.19;33084 B08064.20;33739 B08064.21;33830 B08064.22;34285 B08064.23;34\
    390 B08064.24;33739 B08064.25;33830 B08064.26;34285 B08064.27;34390 B08064.28;34520 B08064.29;\
    34592 B08064.30;34634 B08064.31;34684 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5650923) 67108864, degreeTerms% "01373 1;01384 \
    -1;04100 -1;04350 -1;07218 -1;07751 -1;05617 -2;06742 -2;09947 -2;10580 -2;08419 -1;09273 -1;1\
    1048 -1;11456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01384 B08064.121;04100 B08064.122;04350 B08064.123;05617 B08064.124;06742 B08064.125;05617 B08\
    064.126;06742 B08064.127;08419 B08064.128;09273 B08064.129;07218 B08064.130;07751 B08064.131;0\
    9947 B08064.132;10580 B08064.133;09947 B08064.134;10580 B08064.135;11048 B08064.136;11456 B080\
    64.137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (4421091) 67108864, degreeTerms% "01373 1;01380 -\
    1;04246 -1;04350 -1;07566 -1;07751 -1;06299 -2;06742 -2;10309 -2;10580 -2;09126 -1;09273 -1;11\
    231 -1;11456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01380 B08064.121;04246 B08064.138;04350 B08064.123;06299 B08064.139;06742 B08064.125;06299 B08\
    064.140;06742 B08064.127;09126 B08064.141;09273 B08064.129;07566 B08064.142;07751 B08064.131;1\
    0309 B08064.143;10580 B08064.133;10309 B08064.144;10580 B08064.135;11231 B08064.145;11456 B080\
    64.137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2951517) 33554432, degreeTerms% "01373 1;0\
    1374 -1;07014 -1;07218 -1;07566 -1;07751 -1;09760 -2;09947 -2;10309 -2;10580 -2;10957 -1;1\
    1048 -1;11231 -1;11456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01374 B08064.121;07014 B08064.146;07218 B08064.130;07566 B08064.142;07751 B08064.131;09760 B08\
    064.147;09947 B08064.132;10309 B08064.143;10580 B08064.133;09760 B08064.148;09947 B08064.134;1\
    0309 B08064.144;10580 B08064.135;10957 B08064.149;11048 B08064.136;11231 B08064.145;11456 B080\
    64.137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01373 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (829135) 33554432, degreeTerms% "01373 1;01376 -\
    1;05045 -1;05617 -1;06299 -1;06742 -1;09760 -1;09947 -1;10309 -1;10580 -1;07471 -1;08419 -1;09\
    126 -1;09273 -1;10957 -1;11048 -1;11231 -1;11456 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01376 B08064.150;05045 B08064.151;05617 B08064.124;06299 B08064.139;06742 B08064.125;07471 B08\
    064.152;08419 B08064.128;09126 B08064.141;09273 B08064.129;09760 B08064.147;09947 B08064.132;1\
    0309 B08064.143;10580 B08064.133;10957 B08064.149;11048 B08064.136;11231 B08064.145;11456 B080\
    64.137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (829135) 33554432, degreeTerms% "01373 1;01376 -\
    1;05045 -1;05617 -1;06299 -1;06742 -1;09760 -1;09947 -1;10309 -1;10580 -1;07471 -1;08419 -1;09\
    126 -1;09273 -1;10957 -1;11048 -1;11231 -1;11456 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1731773) 67108864, degreeTerms% "07011 1;07016 \
    -1;16773 -1;17452 -1;18938 -1;20033 -1;19895 -1;20212 -1;23526 -1;23697 -1;24488 -2;25055 -2;2\
    5982 -2;28135 -2;27619 -2;28673 -2;32220 -2;32719 -2;28095 -1;34723 -1;30302 -1;34892 -1;3491\
    0 -1;34990 -1;35032 -1;35125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07016 B08064.153;16773 B08064.154;17452 B08064.155;18938 B08064.156;20033 B08064.157;19895 B08\
    064.158;20212 B08064.159;23526 B08064.160;23697 B08064.161;24488 B08064.162;25055 B08064.163;2\
    5982 B08064.164;28135 B08064.165;27619 B08064.166;28673 B08064.167;32220 B08064.168;32719 B080\
    64.169;24488 B08064.170;25055 B08064.171;25982 B08064.172;28135 B08064.173;27619 B08064.174;28\
    673 B08064.175;32220 B08064.176;32719 B08064.177;28095 B08064.178;34723 B08064.179;30302 B0806\
    4.180;34892 B08064.181;34910 B08064.182;34990 B08064.183;35032 B08064.184;35125 B08064.185"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-14182305) 67108864, degreeTerms% "07011 1;\
    07015 -1;17025 -1;17452 -1;18962 -1;20033 -1;20103 -1;20212 -1;23648 -1;23697 -1;24696 -2;\
    25055 -2;26061 -2;28135 -2;28442 -2;28673 -2;32587 -2;32719 -2;30397 -1;34723 -1;30492 -1;\
    34892 -1;34948 -1;34990 -1;35074 -1;35125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07015 B08064.153;17025 B08064.186;17452 B08064.155;18962 B08064.187;20033 B08064.157;20103 B08\
    064.188;20212 B08064.159;23648 B08064.189;23697 B08064.161;24696 B08064.190;25055 B08064.163;2\
    6061 B08064.191;28135 B08064.165;28442 B08064.192;28673 B08064.167;32587 B08064.193;32719 B080\
    64.169;24696 B08064.194;25055 B08064.171;26061 B08064.195;28135 B08064.173;28442 B08064.196;28\
    673 B08064.175;32587 B08064.197;32719 B08064.177;30397 B08064.198;34723 B08064.179;30492 B0806\
    4.199;34892 B08064.181;34948 B08064.200;34990 B08064.183;35074 B08064.201;35125 B08064.185"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1514555) 67108864, degreeTerms% "07011 1;0\
    7014 -1;17653 -1;18938 -1;18962 -1;20033 -1;23482 -1;23526 -1;23648 -1;23697 -1;19017 -2;2\
    5982 -2;26061 -2;28135 -2;32128 -2;32220 -2;32587 -2;32719 -2;20806 -1;30302 -1;30492 -1;3\
    4892 -1;33116 -1;35032 -1;35074 -1;35125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07014 B08064.153;17653 B08064.202;18938 B08064.156;18962 B08064.187;20033 B08064.157;23482 B08\
    064.203;23526 B08064.160;23648 B08064.189;23697 B08064.161;19017 B08064.204;25982 B08064.164;2\
    6061 B08064.191;28135 B08064.165;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B080\
    64.169;19017 B08064.206;25982 B08064.172;26061 B08064.195;28135 B08064.173;32128 B08064.207;32\
    220 B08064.176;32587 B08064.197;32719 B08064.177;20806 B08064.208;30302 B08064.180;30492 B0806\
    4.199;34892 B08064.181;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (3633999) 67108864, degreeTerms% "07011 1;07013 -\
    1;18934 -1;19895 -1;20103 -1;20212 -1;23482 -1;23526 -1;23648 -1;23697 -1;27456 -2;27619 -2;28\
    442 -2;28673 -2;32128 -2;32220 -2;32587 -2;32719 -2;29675 -1;34910 -1;34948 -1;34990 -1;33116 \
    -1;35032 -1;35074 -1;35125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07013 B08064.153;18934 B08064.210;19895 B08064.158;20103 B08064.188;20212 B08064.159;23482 B08\
    064.203;23526 B08064.160;23648 B08064.189;23697 B08064.161;27456 B08064.211;27619 B08064.166;2\
    8442 B08064.192;28673 B08064.167;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B080\
    64.169;27456 B08064.212;27619 B08064.174;28442 B08064.196;28673 B08064.175;32128 B08064.207;32\
    220 B08064.176;32587 B08064.197;32719 B08064.177;29675 B08064.213;34910 B08064.182;34948 B0806\
    4.200;34990 B08064.183;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07011 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (137181) 33554432, degreeTerms% "07011 1;0701\
    2 -1;18073 -1;24488 -1;24696 -1;25055 -1;19017 -1;25982 -1;26061 -1;28135 -1;27456 -1;2761\
    9 -1;28442 -1;28673 -1;32128 -1;32220 -1;32587 -1;32719 -1;20010 -1;28095 -1;30397 -1;3472\
    3 -1;20806 -1;30302 -1;30492 -1;34892 -1;29675 -1;34910 -1;34948 -1;34990 -1;33116 -1;3503\
    2 -1;35074 -1;35125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07012 B08064.214;18073 B08064.215;24488 B08064.162;24696 B08064.190;25055 B08064.163;19017 B08\
    064.204;25982 B08064.164;26061 B08064.191;28135 B08064.165;27456 B08064.211;27619 B08064.166;2\
    8442 B08064.192;28673 B08064.167;32128 B08064.205;32220 B08064.168;32587 B08064.193;32719 B080\
    64.169;20010 B08064.216;28095 B08064.178;30397 B08064.198;34723 B08064.179;20806 B08064.208;30\
    302 B08064.180;30492 B08064.199;34892 B08064.181;29675 B08064.213;34910 B08064.182;34948 B0806\
    4.200;34990 B08064.183;33116 B08064.209;35032 B08064.184;35074 B08064.201;35125 B08064.185"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (137181) 33554432, degreeTerms% "07011 1;0701\
    2 -1;18073 -1;24488 -1;24696 -1;25055 -1;19017 -1;25982 -1;26061 -1;28135 -1;27456 -1;2761\
    9 -1;28442 -1;28673 -1;32128 -1;32220 -1;32587 -1;32719 -1;20010 -1;28095 -1;30397 -1;3472\
    3 -1;20806 -1;30302 -1;30492 -1;34892 -1;29675 -1;34910 -1;34948 -1;34990 -1;33116 -1;3503\
    2 -1;35074 -1;35125 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-575237) 8388608, degreeTerms% "01310 1;0132\
    5 -1;04081 -1;04331 -1;07230 -1;07758 -1;05512 -1;06676 -1;09870 -1;10489 -1;05554 -1;0671\
    7 -1;09912 -1;10538 -1;08358 -1;09231 -1;11009 -1;11435 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01325 B08064.121;04081 B08064.122;04331 B08064.123;05512 B08064.124;06676 B08064.125;05554 B08\
    064.126;06717 B08064.127;08358 B08064.128;09231 B08064.129;07230 B08064.130;07758 B08064.131;0\
    9870 B08064.132;10489 B08064.133;09912 B08064.134;10538 B08064.135;11009 B08064.136;11435 B080\
    64.137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1965815) 67108864, degreeTerms% "01310 1;01320 -\
    1;04223 -1;04331 -1;07573 -1;07758 -1;06222 -1;06676 -1;10283 -1;10489 -1;06264 -1;06717 -1;10\
    315 -1;10538 -1;09100 -1;09231 -1;11210 -1;11435 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01320 B08064.121;04223 B08064.138;04331 B08064.123;06222 B08064.139;06676 B08064.125;06264 B08\
    064.140;06717 B08064.127;09100 B08064.141;09231 B08064.129;07573 B08064.142;07758 B08064.131;1\
    0283 B08064.143;10489 B08064.133;10315 B08064.217;10538 B08064.135;11210 B08064.145;11435 B080\
    64.137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1058139) 33554432, degreeTerms% "01310 1;01311 \
    -1;07021 -1;07230 -1;07573 -1;07758 -1;09749 -1;09870 -1;10283 -1;10489 -1;09766 -1;09912 -1;1\
    0315 -1;10538 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01311 B08064.121;07021 B08064.146;07230 B08064.130;07573 B08064.142;07758 B08064.131;09749 B08\
    064.147;09870 B08064.132;10283 B08064.143;10489 B08064.133;09766 B08064.218;09912 B08064.134;1\
    0315 B08064.217;10538 B08064.135;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B080\
    64.137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3133191) 33554432, degreeTerms% "01310 1;01316 -\
    1;05002 -1;05512 -1;06222 -1;06676 -1;09749 -1;09870 -1;10283 -1;10489 -1;07434 -1;08358 -1;09\
    100 -1;09231 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01316 B08064.121;05002 B08064.151;05512 B08064.124;06222 B08064.139;06676 B08064.125;07434 B08\
    064.152;08358 B08064.128;09100 B08064.141;09231 B08064.129;09749 B08064.147;09870 B08064.132;1\
    0283 B08064.143;10489 B08064.133;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B080\
    64.137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01310 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (6981801) 67108864, degreeTerms% "01310 1;01313 -\
    1;05020 -1;05554 -1;06264 -1;06717 -1;09766 -1;09912 -1;10315 -1;10538 -1;07434 -1;08358 -1;09\
    100 -1;09231 -1;10940 -1;11009 -1;11210 -1;11435 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01313 B08064.121;05020 B08064.219;05554 B08064.126;06264 B08064.140;06717 B08064.127;07434 B08\
    064.152;08358 B08064.128;09100 B08064.141;09231 B08064.129;09766 B08064.218;09912 B08064.134;1\
    0315 B08064.217;10538 B08064.135;10940 B08064.149;11009 B08064.136;11210 B08064.145;11435 B080\
    64.137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4477615) 67108864, degreeTerms% "07017 1;07023 -\
    1;16774 -1;17453 -1;18941 -1;20035 -1;19897 -1;20213 -1;23528 -1;23698 -1;24481 -1;25056 -1;25\
    985 -1;28137 -1;27613 -1;28665 -1;32221 -1;32720 -1;24489 -1;25057 -1;25986 -1;28138 -1;27620 \
    -1;28674 -1;32222 -1;32721 -1;28080 -1;34724 -1;30305 -1;34893 -1;34911 -1;34991 -1;35033 -1;3\
    5126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07023 B08064.153;16774 B08064.154;17453 B08064.155;18941 B08064.156;20035 B08064.157;19897 B08\
    064.158;20213 B08064.159;23528 B08064.160;23698 B08064.161;24481 B08064.162;25056 B08064.163;2\
    5985 B08064.164;28137 B08064.165;27613 B08064.220;28665 B08064.167;32221 B08064.168;32720 B080\
    64.169;24489 B08064.170;25057 B08064.171;25986 B08064.172;28138 B08064.173;27620 B08064.174;28\
    674 B08064.175;32222 B08064.176;32721 B08064.177;28080 B08064.178;34724 B08064.179;30305 B0806\
    4.180;34893 B08064.181;34911 B08064.182;34991 B08064.183;35033 B08064.184;35126 B08064.185"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-9474313) 33554432, degreeTerms% "07017 1;07\
    022 -1;17026 -1;17453 -1;18967 -1;20035 -1;20104 -1;20213 -1;23649 -1;23698 -1;24697 -1;25\
    056 -1;26067 -1;28137 -1;28434 -1;28665 -1;32588 -1;32720 -1;24698 -1;25057 -1;26069 -1;28\
    138 -1;28443 -1;28674 -1;32589 -1;32721 -1;30400 -1;34724 -1;30496 -1;34893 -1;34949 -1;34\
    991 -1;35075 -1;35126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07022 B08064.153;17026 B08064.186;17453 B08064.155;18967 B08064.187;20035 B08064.157;20104 B08\
    064.188;20213 B08064.159;23649 B08064.189;23698 B08064.161;24697 B08064.190;25056 B08064.163;2\
    6067 B08064.191;28137 B08064.165;28434 B08064.192;28665 B08064.167;32588 B08064.193;32720 B080\
    64.169;24698 B08064.194;25057 B08064.171;26069 B08064.195;28138 B08064.173;28443 B08064.196;28\
    674 B08064.175;32589 B08064.197;32721 B08064.177;30400 B08064.198;34724 B08064.179;30496 B0806\
    4.199;34893 B08064.181;34949 B08064.200;34991 B08064.183;35075 B08064.201;35126 B08064.185"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (389187) 16777216, degreeTerms% "07017 1;07021 -\
    1;17655 -1;18941 -1;18967 -1;20035 -1;23483 -1;23528 -1;23649 -1;23698 -1;19020 -1;25985 -1;26\
    067 -1;28137 -1;32129 -1;32221 -1;32588 -1;32720 -1;19023 -1;25986 -1;26069 -1;28138 -1;32130 \
    -1;32222 -1;32589 -1;32721 -1;20809 -1;30305 -1;30496 -1;34893 -1;33101 -1;35033 -1;35075 -1;3\
    5126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07021 B08064.153;17655 B08064.202;18941 B08064.156;18967 B08064.187;20035 B08064.157;23483 B08\
    064.203;23528 B08064.160;23649 B08064.189;23698 B08064.161;19020 B08064.204;25985 B08064.164;2\
    6067 B08064.191;28137 B08064.165;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B080\
    64.169;19023 B08064.206;25986 B08064.172;26069 B08064.195;28138 B08064.173;32130 B08064.207;32\
    222 B08064.176;32589 B08064.197;32721 B08064.177;20809 B08064.208;30305 B08064.180;30496 B0806\
    4.199;34893 B08064.181;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (74765) 2097152, degreeTerms% "07017 1;0702\
    0 -1;18931 -1;19897 -1;20104 -1;20213 -1;23483 -1;23528 -1;23649 -1;23698 -1;27446 -1;2761\
    3 -1;28434 -1;28665 -1;32129 -1;32221 -1;32588 -1;32720 -1;27450 -1;27620 -1;28443 -1;2867\
    4 -1;32130 -1;32222 -1;32589 -1;32721 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;3503\
    3 -1;35075 -1;35126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07020 B08064.153;18931 B08064.210;19897 B08064.158;20104 B08064.188;20213 B08064.159;23483 B08\
    064.203;23528 B08064.160;23649 B08064.189;23698 B08064.161;27446 B08064.211;27613 B08064.220;2\
    8434 B08064.192;28665 B08064.167;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B080\
    64.169;27450 B08064.212;27620 B08064.174;28443 B08064.196;28674 B08064.175;32130 B08064.207;32\
    222 B08064.176;32589 B08064.197;32721 B08064.177;29668 B08064.221;34911 B08064.182;34949 B0806\
    4.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1823321) 16777216, degreeTerms% "07017 1;07\
    019 -1;18058 -1;24481 -1;24697 -1;25056 -1;19020 -1;25985 -1;26067 -1;28137 -1;27446 -1;27\
    613 -1;28434 -1;28665 -1;32129 -1;32221 -1;32588 -1;32720 -1;20002 -1;28080 -1;30400 -1;34\
    724 -1;20809 -1;30305 -1;30496 -1;34893 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;35\
    033 -1;35075 -1;35126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07019 B08064.153;18058 B08064.215;24481 B08064.162;24697 B08064.190;25056 B08064.163;19020 B08\
    064.204;25985 B08064.164;26067 B08064.191;28137 B08064.165;27446 B08064.211;27613 B08064.220;2\
    8434 B08064.192;28665 B08064.167;32129 B08064.205;32221 B08064.168;32588 B08064.193;32720 B080\
    64.169;20002 B08064.216;28080 B08064.178;30400 B08064.198;34724 B08064.179;20809 B08064.208;30\
    305 B08064.180;30496 B08064.199;34893 B08064.181;29668 B08064.221;34911 B08064.182;34949 B0806\
    4.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07017 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (796829) 16777216, degreeTerms% "07017 1;07018 -\
    1;18075 -1;24489 -1;24698 -1;25057 -1;19023 -1;25986 -1;26069 -1;28138 -1;27450 -1;27620 -1;28\
    443 -1;28674 -1;32130 -1;32222 -1;32589 -1;32721 -1;20002 -1;28080 -1;30400 -1;34724 -1;20809 \
    -1;30305 -1;30496 -1;34893 -1;29668 -1;34911 -1;34949 -1;34991 -1;33101 -1;35033 -1;35075 -1;3\
    5126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07018 B08064.153;18075 B08064.222;24489 B08064.170;24698 B08064.194;25057 B08064.171;19023 B08\
    064.206;25986 B08064.172;26069 B08064.195;28138 B08064.173;27450 B08064.212;27620 B08064.174;2\
    8443 B08064.196;28674 B08064.175;32130 B08064.207;32222 B08064.176;32589 B08064.197;32721 B080\
    64.177;20002 B08064.216;28080 B08064.178;30400 B08064.198;34724 B08064.179;20809 B08064.208;30\
    305 B08064.180;30496 B08064.199;34893 B08064.181;29668 B08064.221;34911 B08064.182;34949 B0806\
    4.200;34991 B08064.183;33101 B08064.209;35033 B08064.184;35075 B08064.201;35126 B08064.185"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-31817) 33554432, degreeTerms% "01389 1;01404 -\
    1;04111 -1;04355 -1;07237 -1;07771 -1;05624 -1;06748 -1;09968 -1;10608 -1;05638 -1;06755 -1;09\
    975 -1;10615 -1;08432 -1;09292 -1;11059 -1;11462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01404 B08064.121;04111 B08064.122;04355 B08064.123;05624 B08064.124;06748 B08064.125;05638 B08\
    064.126;06755 B08064.127;08432 B08064.128;09292 B08064.129;07237 B08064.130;07771 B08064.131;0\
    9968 B08064.132;10608 B08064.133;09975 B08064.134;10615 B08064.135;11059 B08064.136;11462 B080\
    64.137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (5732867) 67108864, degreeTerms% "01389 1;01399 \
    -1;04240 -1;04355 -1;07584 -1;07771 -1;06306 -1;06748 -1;10328 -1;10608 -1;06320 -1;06755 -1;1\
    0335 -1;10615 -1;09136 -1;09292 -1;11237 -1;11462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01399 B08064.121;04240 B08064.223;04355 B08064.123;06306 B08064.139;06748 B08064.125;06320 B08\
    064.140;06755 B08064.127;09136 B08064.141;09292 B08064.129;07584 B08064.142;07771 B08064.131;1\
    0328 B08064.143;10608 B08064.133;10335 B08064.144;10615 B08064.135;11237 B08064.145;11462 B080\
    64.137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08240


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3183663) 33554432, degreeTerms% "01389 1;01390 \
    -1;07028 -1;07237 -1;07584 -1;07771 -1;09772 -1;09968 -1;10328 -1;10608 -1;09776 -1;09975 -1;1\
    0335 -1;10615 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01390 B08064.121;07028 B08064.146;07237 B08064.130;07584 B08064.142;07771 B08064.131;09772 B08\
    064.147;09968 B08064.132;10328 B08064.143;10608 B08064.133;09776 B08064.148;09975 B08064.134;1\
    0335 B08064.144;10615 B08064.135;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B080\
    64.137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (2553659) 67108864, degreeTerms% "01389 1;01395 -\
    1;05032 -1;05624 -1;06306 -1;06748 -1;09772 -1;09968 -1;10328 -1;10608 -1;07465 -1;08432 -1;09\
    136 -1;09292 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01395 B08064.121;05032 B08064.224;05624 B08064.124;06306 B08064.139;06748 B08064.125;07465 B08\
    064.152;08432 B08064.128;09136 B08064.141;09292 B08064.129;09772 B08064.147;09968 B08064.132;1\
    0328 B08064.143;10608 B08064.133;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B080\
    64.137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01389 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (4263395) 67108864, degreeTerms% "01389 1;01392 -\
    1;05056 -1;05638 -1;06320 -1;06755 -1;09776 -1;09975 -1;10335 -1;10615 -1;07465 -1;08432 -1;09\
    136 -1;09292 -1;10968 -1;11059 -1;11237 -1;11462 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01392 B08064.121;05056 B08064.219;05638 B08064.126;06320 B08064.140;06755 B08064.127;07465 B08\
    064.152;08432 B08064.128;09136 B08064.141;09292 B08064.129;09776 B08064.148;09975 B08064.134;1\
    0335 B08064.144;10615 B08064.135;10968 B08064.149;11059 B08064.136;11237 B08064.145;11462 B080\
    64.137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-171171) 16777216, degreeTerms% "07024 1;07030 -\
    1;16776 -1;17454 -1;18943 -1;20037 -1;19898 -1;20215 -1;23529 -1;23700 -1;24491 -1;25058 -1;25\
    988 -1;28140 -1;27621 -1;28676 -1;32223 -1;32723 -1;24493 -1;25059 -1;25990 -1;28141 -1;27622 \
    -1;28677 -1;32224 -1;32724 -1;28092 -1;34727 -1;30307 -1;34894 -1;34914 -1;34992 -1;35034 -1;3\
    5127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07030 B08064.153;16776 B08064.154;17454 B08064.155;18943 B08064.156;20037 B08064.157;19898 B08\
    064.158;20215 B08064.159;23529 B08064.160;23700 B08064.161;24491 B08064.162;25058 B08064.163;2\
    5988 B08064.164;28140 B08064.165;27621 B08064.166;28676 B08064.167;32223 B08064.168;32723 B080\
    64.169;24493 B08064.170;25059 B08064.171;25990 B08064.172;28141 B08064.173;27622 B08064.174;28\
    677 B08064.175;32224 B08064.176;32724 B08064.177;28092 B08064.178;34727 B08064.179;30307 B0806\
    4.180;34894 B08064.181;34914 B08064.182;34992 B08064.183;35034 B08064.184;35127 B08064.185"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-12957839) 67108864, degreeTerms% "07024 1;0\
    7029 -1;17017 -1;17454 -1;18965 -1;20037 -1;20106 -1;20215 -1;23651 -1;23700 -1;24678 -1;2\
    5058 -1;26064 -1;28140 -1;28445 -1;28676 -1;32591 -1;32723 -1;24691 -1;25059 -1;26065 -1;2\
    8141 -1;28446 -1;28677 -1;32592 -1;32724 -1;30399 -1;34727 -1;30495 -1;34894 -1;34950 -1;3\
    4992 -1;35076 -1;35127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07029 B08064.153;17017 B08064.186;17454 B08064.155;18965 B08064.187;20037 B08064.157;20106 B08\
    064.188;20215 B08064.159;23651 B08064.189;23700 B08064.161;24678 B08064.190;25058 B08064.163;2\
    6064 B08064.191;28140 B08064.165;28445 B08064.192;28676 B08064.167;32591 B08064.193;32723 B080\
    64.169;24691 B08064.194;25059 B08064.171;26065 B08064.195;28141 B08064.173;28446 B08064.196;28\
    677 B08064.175;32592 B08064.197;32724 B08064.177;30399 B08064.198;34727 B08064.179;30495 B0806\
    4.199;34894 B08064.181;34950 B08064.200;34992 B08064.183;35076 B08064.201;35127 B08064.185"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2202613) 33554432, degreeTerms% "07024 1;07028 -\
    1;17656 -1;18943 -1;18965 -1;20037 -1;23484 -1;23529 -1;23651 -1;23700 -1;19021 -1;25988 -1;26\
    064 -1;28140 -1;32131 -1;32223 -1;32591 -1;32723 -1;19024 -1;25990 -1;26065 -1;28141 -1;32132 \
    -1;32224 -1;32592 -1;32724 -1;20811 -1;30307 -1;30495 -1;34894 -1;33107 -1;35034 -1;35076 -1;3\
    5127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07028 B08064.153;17656 B08064.202;18943 B08064.156;18965 B08064.187;20037 B08064.157;23484 B08\
    064.203;23529 B08064.160;23651 B08064.189;23700 B08064.161;19021 B08064.204;25988 B08064.164;2\
    6064 B08064.191;28140 B08064.165;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B080\
    64.169;19024 B08064.206;25990 B08064.172;26065 B08064.195;28141 B08064.173;32132 B08064.207;32\
    224 B08064.176;32592 B08064.197;32724 B08064.177;20811 B08064.208;30307 B08064.180;30495 B0806\
    4.199;34894 B08064.181;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-212519) 16777216, degreeTerms% "07024 1;07027 -\
    1;18935 -1;19898 -1;20106 -1;20215 -1;23484 -1;23529 -1;23651 -1;23700 -1;27455 -1;27621 -1;28\
    445 -1;28676 -1;32131 -1;32223 -1;32591 -1;32723 -1;27459 -1;27622 -1;28446 -1;28677 -1;32132 \
    -1;32224 -1;32592 -1;32724 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35034 -1;35076 -1;3\
    5127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07027 B08064.153;18935 B08064.210;19898 B08064.158;20106 B08064.188;20215 B08064.159;23484 B08\
    064.203;23529 B08064.160;23651 B08064.189;23700 B08064.161;27455 B08064.225;27621 B08064.166;2\
    8445 B08064.192;28676 B08064.167;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B080\
    64.169;27459 B08064.212;27622 B08064.174;28446 B08064.196;28677 B08064.175;32132 B08064.207;32\
    224 B08064.176;32592 B08064.197;32724 B08064.177;29672 B08064.213;34914 B08064.182;34950 B0806\
    4.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1062659) 33554432, degreeTerms% "07024 1;07\
    026 -1;18064 -1;24491 -1;24678 -1;25058 -1;19021 -1;25988 -1;26064 -1;28140 -1;27455 -1;27\
    621 -1;28445 -1;28676 -1;32131 -1;32223 -1;32591 -1;32723 -1;20008 -1;28092 -1;30399 -1;34\
    727 -1;20811 -1;30307 -1;30495 -1;34894 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35\
    034 -1;35076 -1;35127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07026 B08064.153;18064 B08064.215;24491 B08064.162;24678 B08064.190;25058 B08064.163;19021 B08\
    064.204;25988 B08064.164;26064 B08064.191;28140 B08064.165;27455 B08064.225;27621 B08064.166;2\
    8445 B08064.192;28676 B08064.167;32131 B08064.205;32223 B08064.168;32591 B08064.193;32723 B080\
    64.169;20008 B08064.216;28092 B08064.178;30399 B08064.198;34727 B08064.179;20811 B08064.208;30\
    307 B08064.180;30495 B08064.199;34894 B08064.181;29672 B08064.213;34914 B08064.182;34950 B0806\
    4.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07024 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3899507) 67108864, degreeTerms% "07024 1;07025 -\
    1;18076 -1;24493 -1;24691 -1;25059 -1;19024 -1;25990 -1;26065 -1;28141 -1;27459 -1;27622 -1;28\
    446 -1;28677 -1;32132 -1;32224 -1;32592 -1;32724 -1;20008 -1;28092 -1;30399 -1;34727 -1;20811 \
    -1;30307 -1;30495 -1;34894 -1;29672 -1;34914 -1;34950 -1;34992 -1;33107 -1;35034 -1;35076 -1;3\
    5127 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07025 B08064.153;18076 B08064.222;24493 B08064.170;24691 B08064.194;25059 B08064.171;19024 B08\
    064.206;25990 B08064.172;26065 B08064.195;28141 B08064.173;27459 B08064.212;27622 B08064.174;2\
    8446 B08064.196;28677 B08064.175;32132 B08064.207;32224 B08064.176;32592 B08064.197;32724 B080\
    64.177;20008 B08064.216;28092 B08064.178;30399 B08064.198;34727 B08064.179;20811 B08064.208;30\
    307 B08064.180;30495 B08064.199;34894 B08064.181;29672 B08064.213;34914 B08064.182;34950 B0806\
    4.200;34992 B08064.183;33107 B08064.209;35034 B08064.184;35076 B08064.201;35127 B08064.185"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4007991) 67108864, degreeTerms% "07031 1;07036 \
    -1;16777 -1;17455 -1;18940 -1;20039 -1;19899 -1;20217 -1;23531 -1;23703 -1;24494 -2;25060 -2;2\
    5984 -2;28143 -2;27624 -2;28679 -2;32228 -2;32728 -2;28096 -1;34728 -1;30304 -1;34895 -1;3491\
    5 -1;34993 -1;35035 -1;35128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07036 B08064.153;16777 B08064.154;17455 B08064.155;18940 B08064.156;20039 B08064.157;19899 B08\
    064.158;20217 B08064.159;23531 B08064.160;23703 B08064.161;24494 B08064.162;25060 B08064.163;2\
    5984 B08064.164;28143 B08064.165;27624 B08064.166;28679 B08064.167;32228 B08064.168;32728 B080\
    64.169;24494 B08064.170;25060 B08064.171;25984 B08064.172;28143 B08064.173;27624 B08064.174;28\
    679 B08064.175;32228 B08064.176;32728 B08064.177;28096 B08064.178;34728 B08064.179;30304 B0806\
    4.180;34895 B08064.181;34915 B08064.182;34993 B08064.183;35035 B08064.184;35128 B08064.185"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-776737) 33554432, degreeTerms% "07031 1;07035 \
    -1;17027 -1;17455 -1;18964 -1;20039 -1;20108 -1;20217 -1;23654 -1;23703 -1;24699 -2;25060 -2;2\
    6063 -2;28143 -2;28448 -2;28679 -2;32596 -2;32728 -2;30398 -1;34728 -1;30493 -1;34895 -1;3495\
    1 -1;34993 -1;35077 -1;35128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07035 B08064.153;17027 B08064.186;17455 B08064.155;18964 B08064.187;20039 B08064.157;20108 B08\
    064.188;20217 B08064.159;23654 B08064.189;23703 B08064.161;24699 B08064.190;25060 B08064.163;2\
    6063 B08064.191;28143 B08064.165;28448 B08064.192;28679 B08064.167;32596 B08064.193;32728 B080\
    64.169;24699 B08064.194;25060 B08064.171;26063 B08064.195;28143 B08064.173;28448 B08064.196;28\
    679 B08064.175;32596 B08064.197;32728 B08064.177;30398 B08064.198;34728 B08064.179;30493 B0806\
    4.199;34895 B08064.181;34951 B08064.200;34993 B08064.183;35077 B08064.201;35128 B08064.185"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1224519) 67108864, degreeTerms% "07031 1;07034 \
    -1;17654 -1;18940 -1;18964 -1;20039 -1;23485 -1;23531 -1;23654 -1;23703 -1;19019 -2;25984 -2;2\
    6063 -2;28143 -2;32136 -2;32228 -2;32596 -2;32728 -2;20808 -1;30304 -1;30493 -1;34895 -1;3311\
    4 -1;35035 -1;35077 -1;35128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07034 B08064.153;17654 B08064.202;18940 B08064.156;18964 B08064.187;20039 B08064.157;23485 B08\
    064.203;23531 B08064.160;23654 B08064.189;23703 B08064.161;19019 B08064.204;25984 B08064.164;2\
    6063 B08064.191;28143 B08064.165;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B080\
    64.169;19019 B08064.206;25984 B08064.172;26063 B08064.195;28143 B08064.173;32136 B08064.207;32\
    228 B08064.176;32596 B08064.197;32728 B08064.177;20808 B08064.208;30304 B08064.180;30493 B0806\
    4.199;34895 B08064.181;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2924927) 33554432, degreeTerms% "07031 1;07033 \
    -1;18923 -1;19899 -1;20108 -1;20217 -1;23485 -1;23531 -1;23654 -1;23703 -1;27458 -2;27624 -2;2\
    8448 -2;28679 -2;32136 -2;32228 -2;32596 -2;32728 -2;29674 -1;34915 -1;34951 -1;34993 -1;3311\
    4 -1;35035 -1;35077 -1;35128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07033 B08064.153;18923 B08064.210;19899 B08064.158;20108 B08064.188;20217 B08064.159;23485 B08\
    064.203;23531 B08064.160;23654 B08064.189;23703 B08064.161;27458 B08064.211;27624 B08064.166;2\
    8448 B08064.192;28679 B08064.167;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B080\
    64.169;27458 B08064.212;27624 B08064.174;28448 B08064.196;28679 B08064.175;32136 B08064.207;32\
    228 B08064.176;32596 B08064.197;32728 B08064.177;29674 B08064.213;34915 B08064.182;34951 B0806\
    4.200;34993 B08064.183;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07031 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (96483) 2097152, degreeTerms% "07031 1;0703\
    2 -1;18074 -1;24494 -1;24699 -1;25060 -1;19019 -1;25984 -1;26063 -1;28143 -1;27458 -1;2762\
    4 -1;28448 -1;28679 -1;32136 -1;32228 -1;32596 -1;32728 -1;20011 -1;28096 -1;30398 -1;3472\
    8 -1;20808 -1;30304 -1;30493 -1;34895 -1;29674 -1;34915 -1;34951 -1;34993 -1;33114 -1;3503\
    5 -1;35077 -1;35128 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07032 B08064.214;18074 B08064.215;24494 B08064.162;24699 B08064.190;25060 B08064.163;19019 B08\
    064.204;25984 B08064.164;26063 B08064.191;28143 B08064.165;27458 B08064.211;27624 B08064.166;2\
    8448 B08064.192;28679 B08064.167;32136 B08064.205;32228 B08064.168;32596 B08064.193;32728 B080\
    64.169;20011 B08064.216;28096 B08064.178;30398 B08064.198;34728 B08064.179;20808 B08064.208;30\
    304 B08064.180;30493 B08064.199;34895 B08064.181;29674 B08064.213;34915 B08064.182;34951 B0806\
    4.200;34993 B08064.183;33114 B08064.209;35035 B08064.184;35077 B08064.201;35128 B08064.185"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (96483) 2097152, degreeTerms% "07031 1;0703\
    2 -1;18074 -1;24494 -1;24699 -1;25060 -1;19019 -1;25984 -1;26063 -1;28143 -1;27458 -1;2762\
    4 -1;28448 -1;28679 -1;32136 -1;32228 -1;32596 -1;32728 -1;20011 -1;28096 -1;30398 -1;3472\
    8 -1;20808 -1;30304 -1;30493 -1;34895 -1;29674 -1;34915 -1;34951 -1;34993 -1;33114 -1;3503\
    5 -1;35077 -1;35128 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-6527921) 67108864, degreeTerms% "00474 1;0047\
    7 -1;01287 -1;01705 -1;02559 -1;03104 -1;02635 -1;03229 -1;03095 -1;03606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00477 B08064.226;01287 B08064.227;02559 B08064.228;02635 B08064.229;03095 B08064.230;01705 B08\
    064.231;03104 B08064.232;03229 B08064.233;03606 B08064.234"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08240
end
end

/- ENReplay.Batches.Degree.B0129 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08256


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1688985) 33554432, degreeTerms% "00474 1;00475 \
    -1;01419 -1;01705 -1;02623 -1;03104 -1;02775 -1;03229 -1;03219 -1;03606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00475 B08256.0;01419 B08256.1;02623 B08256.2;02775 B08256.3;03219 B08256.4;01705 B08256.5;0310\
    4 B08256.6;03229 B08256.7;03606 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1049661) 67108864, degreeTerms% "00474 1;00486 -\
    1;01278 -1;02559 -1;02623 -1;03104 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00486 B08256.0;01278 B08256.9;01698 B08256.10;02559 B08256.11;03095 B08256.12;02623 B08256.2;0\
    3219 B08256.4;03104 B08256.6;03606 B08256.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00474 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-10588305) 67108864, degreeTerms% "00474 1;0048\
    2 -1;01415 -1;02635 -1;02775 -1;03229 -1;01698 -1;03095 -1;03219 -1;03606 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00482 B08256.0;01415 B08256.13;01698 B08256.10;02635 B08256.14;03095 B08256.12;02775 B08256.3;\
    03219 B08256.4;03229 B08256.7;03606 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-364139) 67108864, degreeTerms% "01273 1;01288 -\
    1;04069 -1;04319 -1;07249 -1;07784 -1;05491 -1;06656 -1;09856 -1;10475 -1;05540 -1;06711 -1;09\
    905 -1;10531 -1;08338 -1;09218 -1;10996 -1;11422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01288 B08256.9;04069 B08256.15;04319 B08256.16;05491 B08256.17;06656 B08256.18;05540 B082\
      56.19;06711 B08256.20;08338 B08256.21;09218 B08256.22;07249 B08256.23;07784 B08256.24;09\
      856 B08256.25;10475 B08256.26;09905 B08256.27;10531 B08256.28;10996 B08256.29;11422 B082\
      56.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-59021) 4194304, degreeTerms% "01273 1;01283 -1;\
    04210 -1;04319 -1;07597 -1;07784 -1;06208 -1;06656 -1;10277 -1;10475 -1;06257 -1;06711 -1;1030\
    8 -1;10531 -1;09089 -1;09218 -1;11197 -1;11422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01283 B08256.9;04210 B08256.31;04319 B08256.16;06208 B08256.32;06656 B08256.18;06257 B082\
      56.33;06711 B08256.20;09089 B08256.34;09218 B08256.22;07597 B08256.35;07784 B08256.24;10\
      277 B08256.36;10475 B08256.26;10308 B08256.37;10531 B08256.28;11197 B08256.38;11422 B082\
      56.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2147709) 67108864, degreeTerms% "01273 1;01274 \
    -1;07041 -1;07249 -1;07597 -1;07784 -1;09745 -1;09856 -1;10277 -1;10475 -1;09759 -1;09905 -1;1\
    0308 -1;10531 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01274 B08256.9;07041 B08256.39;07249 B08256.23;07597 B08256.35;07784 B08256.24;09745 B082\
      56.40;09856 B08256.25;10277 B08256.36;10475 B08256.26;09759 B08256.41;09905 B08256.27;10\
      308 B08256.37;10531 B08256.28;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B082\
      56.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (909739) 33554432, degreeTerms% "01273 1;0127\
    9 -1;04991 -1;05491 -1;06208 -1;06656 -1;09745 -1;09856 -1;10277 -1;10475 -1;07409 -1;0833\
    8 -1;09089 -1;09218 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01279 B08256.9;04991 B08256.43;05491 B08256.17;06208 B08256.32;06656 B08256.18;07409 B082\
      56.44;08338 B08256.21;09089 B08256.34;09218 B08256.22;09745 B08256.40;09856 B08256.25;10\
      277 B08256.36;10475 B08256.26;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B082\
      56.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01273 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (863153) 16777216, degreeTerms% "01273 1;0127\
    6 -1;05013 -1;05540 -1;06257 -1;06711 -1;09759 -1;09905 -1;10308 -1;10531 -1;07409 -1;0833\
    8 -1;09089 -1;09218 -1;10930 -1;10996 -1;11197 -1;11422 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01276 B08256.9;05013 B08256.45;05540 B08256.19;06257 B08256.33;06711 B08256.20;07409 B082\
      56.44;08338 B08256.21;09089 B08256.34;09218 B08256.22;09759 B08256.41;09905 B08256.27;10\
      308 B08256.37;10531 B08256.28;10930 B08256.42;10996 B08256.29;11197 B08256.38;11422 B082\
      56.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (399897) 8388608, degreeTerms% "07037 1;0704\
    3 -1;16778 -1;17456 -1;18953 -1;20046 -1;19895 -1;20218 -1;23533 -1;23704 -1;24480 -1;2506\
    2 -1;26006 -1;28154 -1;27610 -1;28664 -1;32229 -1;32729 -1;24495 -1;25070 -1;26012 -1;2816\
    2 -1;27619 -1;28681 -1;32237 -1;32738 -1;28074 -1;34729 -1;30313 -1;34896 -1;34916 -1;3499\
    4 -1;35036 -1;35129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07043 B08256.46;16778 B08256.47;17456 B08256.48;18953 B08256.49;20046 B08256.50;19895 B08256.5\
    1;20218 B08256.52;23533 B08256.53;23704 B08256.54;24480 B08256.55;25062 B08256.56;26006 B08256\
    .57;28154 B08256.58;27610 B08256.59;28664 B08256.60;32229 B08256.61;32729 B08256.62;24495 B082\
    56.63;25070 B08256.64;26012 B08256.65;28162 B08256.66;27619 B08256.67;28681 B08256.68;32237 B0\
    8256.69;32738 B08256.70;28074 B08256.71;34729 B08256.72;30313 B08256.73;34896 B08256.74;34916 \
    B08256.75;34994 B08256.76;35036 B08256.77;35129 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6213573) 67108864, degreeTerms% "07037 1;07\
    042 -1;17028 -1;17456 -1;18984 -1;20046 -1;20109 -1;20218 -1;23655 -1;23704 -1;24701 -1;25\
    062 -1;26100 -1;28154 -1;28433 -1;28664 -1;32597 -1;32729 -1;24705 -1;25070 -1;26105 -1;28\
    162 -1;28450 -1;28681 -1;32606 -1;32738 -1;30413 -1;34729 -1;30515 -1;34896 -1;34952 -1;34\
    994 -1;35078 -1;35129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07042 B08256.46;17028 B08256.79;17456 B08256.48;18984 B08256.80;20046 B08256.50;20109 B08256.8\
    1;20218 B08256.52;23655 B08256.82;23704 B08256.54;24701 B08256.83;25062 B08256.56;26100 B08256\
    .84;28154 B08256.58;28433 B08256.85;28664 B08256.60;32597 B08256.86;32729 B08256.62;24705 B082\
    56.87;25070 B08256.64;26105 B08256.88;28162 B08256.66;28450 B08256.89;28681 B08256.68;32606 B0\
    8256.90;32738 B08256.70;30413 B08256.91;34729 B08256.72;30515 B08256.92;34896 B08256.74;34952 \
    B08256.93;34994 B08256.76;35078 B08256.94;35129 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1485) 131072, degreeTerms% "07037 1;07041 \
    -1;17661 -1;18953 -1;18984 -1;20046 -1;23487 -1;23533 -1;23655 -1;23704 -1;19038 -1;26006 \
    -1;26100 -1;28154 -1;32137 -1;32229 -1;32597 -1;32729 -1;19050 -1;26012 -1;26105 -1;28162 \
    -1;32142 -1;32237 -1;32606 -1;32738 -1;20815 -1;30313 -1;30515 -1;34896 -1;33095 -1;35036 \
    -1;35078 -1;35129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07041 B08256.46;17661 B08256.95;18953 B08256.49;18984 B08256.80;20046 B08256.50;23487 B08256.9\
    6;23533 B08256.53;23655 B08256.82;23704 B08256.54;19038 B08256.97;26006 B08256.57;26100 B08256\
    .84;28154 B08256.58;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;19050 B082\
    56.99;26012 B08256.65;26105 B08256.88;28162 B08256.66;32142 B08256.100;32237 B08256.69;32606 B\
    08256.90;32738 B08256.70;20815 B08256.101;30313 B08256.73;30515 B08256.92;34896 B08256.74;3309\
    5 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2335151) 67108864, degreeTerms% "07037 1;0\
    7040 -1;18929 -1;19895 -1;20109 -1;20218 -1;23487 -1;23533 -1;23655 -1;23704 -1;27444 -1;2\
    7610 -1;28433 -1;28664 -1;32137 -1;32229 -1;32597 -1;32729 -1;27449 -1;27619 -1;28450 -1;2\
    8681 -1;32142 -1;32237 -1;32606 -1;32738 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;3\
    5036 -1;35078 -1;35129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07040 B08256.46;18929 B08256.103;19895 B08256.51;20109 B08256.81;20218 B08256.52;23487 B08256.\
    96;23533 B08256.53;23655 B08256.82;23704 B08256.54;27444 B08256.104;27610 B08256.59;28433 B082\
    56.85;28664 B08256.60;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;27449 B0\
    8256.105;27619 B08256.67;28450 B08256.89;28681 B08256.68;32142 B08256.100;32237 B08256.69;3260\
    6 B08256.90;32738 B08256.70;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;3\
    3095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2516887) 33554432, degreeTerms% "07037 1;0\
    7039 -1;18055 -1;24480 -1;24701 -1;25062 -1;19038 -1;26006 -1;26100 -1;28154 -1;27444 -1;2\
    7610 -1;28433 -1;28664 -1;32137 -1;32229 -1;32597 -1;32729 -1;19998 -1;28074 -1;30413 -1;3\
    4729 -1;20815 -1;30313 -1;30515 -1;34896 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;3\
    5036 -1;35078 -1;35129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07039 B08256.46;18055 B08256.107;24480 B08256.55;24701 B08256.83;25062 B08256.56;19038 B08256.\
    97;26006 B08256.57;26100 B08256.84;28154 B08256.58;27444 B08256.104;27610 B08256.59;28433 B082\
    56.85;28664 B08256.60;32137 B08256.98;32229 B08256.61;32597 B08256.86;32729 B08256.62;19998 B0\
    8256.108;28074 B08256.71;30413 B08256.91;34729 B08256.72;20815 B08256.101;30313 B08256.73;3051\
    5 B08256.92;34896 B08256.74;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;3\
    3095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07037 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (151951) 16777216, degreeTerms% "07037 1;07038 -\
    1;18080 -1;24495 -1;24705 -1;25070 -1;19050 -1;26012 -1;26105 -1;28162 -1;27449 -1;27619 -1;28\
    450 -1;28681 -1;32142 -1;32237 -1;32606 -1;32738 -1;19998 -1;28074 -1;30413 -1;34729 -1;20815 \
    -1;30313 -1;30515 -1;34896 -1;29660 -1;34916 -1;34952 -1;34994 -1;33095 -1;35036 -1;35078 -1;3\
    5129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07038 B08256.46;18080 B08256.109;24495 B08256.63;24705 B08256.87;25070 B08256.64;19050 B08256.\
    99;26012 B08256.65;26105 B08256.88;28162 B08256.66;27449 B08256.105;27619 B08256.67;28450 B082\
    56.89;28681 B08256.68;32142 B08256.100;32237 B08256.69;32606 B08256.90;32738 B08256.70;19998 B\
    08256.108;28074 B08256.71;30413 B08256.91;34729 B08256.72;20815 B08256.101;30313 B08256.73;305\
    15 B08256.92;34896 B08256.74;29660 B08256.106;34916 B08256.75;34952 B08256.93;34994 B08256.76;\
    33095 B08256.102;35036 B08256.77;35078 B08256.94;35129 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6449983) 67108864, degreeTerms% "00502 1;0050\
    9 -1;01304 -1;01721 -1;02580 -2;03141 -2;03153 -1;03623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00509 B08256.0;01304 B08256.9;01721 B08256.10;02580 B08256.11;03141 B08256.12;02580 B08256.2;0\
    3141 B08256.4;03153 B08256.6;03623 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4908375) 67108864, degreeTerms% "00502 1;0050\
    6 -1;01437 -1;01721 -1;02699 -2;03141 -2;03235 -1;03623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00506 B08256.0;01437 B08256.13;01721 B08256.10;02699 B08256.14;03141 B08256.12;02699 B08256.11\
    0;03141 B08256.4;03235 B08256.7;03623 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08272


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00502 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 \
    -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00503 B08256.111;01336 B08256.112;02580 B08256.11;02699 B08256.14;03141 B08256.12;01730 B08256\
    .5;03153 B08256.6;03235 B08256.7;03623 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1322873) 33554432, degreeTerms% "00502 1;00503 \
    -1;01336 -1;02580 -1;02699 -1;03141 -1;01730 -1;03153 -1;03235 -1;03623 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (222097) 16777216, degreeTerms% "01294 1;0130\
    5 -1;04075 -1;04325 -1;07254 -1;07790 -1;05498 -2;06669 -2;09863 -2;10482 -2;08345 -1;0922\
    5 -1;11003 -1;11429 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01305 B08256.9;04075 B08256.15;04325 B08256.16;05498 B08256.17;06669 B08256.18;05498 B082\
      56.19;06669 B08256.20;08345 B08256.21;09225 B08256.22;07254 B08256.23;07790 B08256.24;09\
      863 B08256.25;10482 B08256.26;09863 B08256.27;10482 B08256.28;11003 B08256.29;11429 B082\
      56.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (797477) 67108864, degreeTerms% "01294 1;0130\
    1 -1;04217 -1;04325 -1;07603 -1;07790 -1;06215 -2;06669 -2;10282 -2;10482 -2;09095 -1;0922\
    5 -1;11204 -1;11429 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01301 B08256.9;04217 B08256.31;04325 B08256.16;06215 B08256.32;06669 B08256.18;06215 B082\
      56.33;06669 B08256.20;09095 B08256.34;09225 B08256.22;07603 B08256.35;07790 B08256.24;10\
      282 B08256.36;10482 B08256.26;10282 B08256.37;10482 B08256.28;11204 B08256.38;11429 B082\
      56.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-926729) 33554432, degreeTerms% "01294 1;01295 -\
    1;07047 -1;07254 -1;07603 -1;07790 -1;09748 -2;09863 -2;10282 -2;10482 -2;10934 -1;11003 -1;11\
    204 -1;11429 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01295 B08256.9;07047 B08256.39;07254 B08256.23;07603 B08256.35;07790 B08256.24;09748 B082\
      56.40;09863 B08256.25;10282 B08256.36;10482 B08256.26;09748 B08256.41;09863 B08256.27;10\
      282 B08256.37;10482 B08256.28;10934 B08256.42;11003 B08256.29;11204 B08256.38;11429 B082\
      56.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01294 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (186617) 16777216, degreeTerms% "01294 1;0129\
    7 -1;04995 -1;05498 -1;06215 -1;06669 -1;09748 -1;09863 -1;10282 -1;10482 -1;07422 -1;0834\
    5 -1;09095 -1;09225 -1;10934 -1;11003 -1;11204 -1;11429 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01297 B08256.113;04995 B08256.43;05498 B08256.17;06215 B08256.32;06669 B08256.18;07422 B08256.\
    44;08345 B08256.21;09095 B08256.34;09225 B08256.22;09748 B08256.40;09863 B08256.25;10282 B0825\
    6.36;10482 B08256.26;10934 B08256.42;11003 B08256.29;11204 B08256.38;11429 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (186617) 16777216, degreeTerms% "01294 1;0129\
    7 -1;04995 -1;05498 -1;06215 -1;06669 -1;09748 -1;09863 -1;10282 -1;10482 -1;07422 -1;0834\
    5 -1;09095 -1;09225 -1;10934 -1;11003 -1;11204 -1;11429 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-27579) 16777216, degreeTerms% "07044 1;0704\
    9 -1;16779 -1;17457 -1;18954 -1;20047 -1;19896 -1;20219 -1;23534 -1;23705 -1;24482 -2;2506\
    4 -2;26007 -2;28155 -2;27612 -2;28666 -2;32230 -2;32730 -2;28077 -1;34730 -1;30316 -1;3489\
    7 -1;34917 -1;34995 -1;35037 -1;35130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07049 B08256.46;16779 B08256.47;17457 B08256.48;18954 B08256.49;20047 B08256.50;19896 B08256.5\
    1;20219 B08256.52;23534 B08256.53;23705 B08256.54;24482 B08256.55;25064 B08256.56;26007 B08256\
    .57;28155 B08256.58;27612 B08256.59;28666 B08256.60;32230 B08256.61;32730 B08256.62;24482 B082\
    56.63;25064 B08256.64;26007 B08256.65;28155 B08256.66;27612 B08256.67;28666 B08256.68;32230 B0\
    8256.69;32730 B08256.70;28077 B08256.71;34730 B08256.72;30316 B08256.73;34897 B08256.74;34917 \
    B08256.75;34995 B08256.76;35037 B08256.77;35130 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6618981) 33554432, degreeTerms% "07044 1;07048 \
    -1;17029 -1;17457 -1;18985 -1;20047 -1;20110 -1;20219 -1;23656 -1;23705 -1;24702 -2;25064 -2;2\
    6102 -2;28155 -2;28435 -2;28666 -2;32598 -2;32730 -2;30414 -1;34730 -1;30516 -1;34897 -1;3495\
    3 -1;34995 -1;35079 -1;35130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07048 B08256.46;17029 B08256.79;17457 B08256.48;18985 B08256.80;20047 B08256.50;20110 B08256.8\
    1;20219 B08256.52;23656 B08256.82;23705 B08256.54;24702 B08256.83;25064 B08256.56;26102 B08256\
    .84;28155 B08256.58;28435 B08256.85;28666 B08256.60;32598 B08256.86;32730 B08256.62;24702 B082\
    56.87;25064 B08256.64;26102 B08256.88;28155 B08256.66;28435 B08256.89;28666 B08256.68;32598 B0\
    8256.90;32730 B08256.70;30414 B08256.91;34730 B08256.72;30516 B08256.92;34897 B08256.74;34953 \
    B08256.93;34995 B08256.76;35079 B08256.94;35130 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1813245) 33554432, degreeTerms% "07044 1;07047 \
    -1;17662 -1;18954 -1;18985 -1;20047 -1;23488 -1;23534 -1;23656 -1;23705 -1;19041 -2;26007 -2;2\
    6102 -2;28155 -2;32138 -2;32230 -2;32598 -2;32730 -2;20818 -1;30316 -1;30516 -1;34897 -1;3309\
    7 -1;35037 -1;35079 -1;35130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07047 B08256.46;17662 B08256.95;18954 B08256.49;18985 B08256.80;20047 B08256.50;23488 B08256.9\
    6;23534 B08256.53;23656 B08256.82;23705 B08256.54;19041 B08256.97;26007 B08256.57;26102 B08256\
    .84;28155 B08256.58;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;19041 B082\
    56.99;26007 B08256.65;26102 B08256.88;28155 B08256.66;32138 B08256.100;32230 B08256.69;32598 B\
    08256.90;32730 B08256.70;20818 B08256.101;30316 B08256.73;30516 B08256.92;34897 B08256.74;3309\
    7 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3227239) 67108864, degreeTerms% "07044 1;0\
    7046 -1;18930 -1;19896 -1;20110 -1;20219 -1;23488 -1;23534 -1;23656 -1;23705 -1;27445 -2;2\
    7612 -2;28435 -2;28666 -2;32138 -2;32230 -2;32598 -2;32730 -2;29663 -1;34917 -1;34953 -1;3\
    4995 -1;33097 -1;35037 -1;35079 -1;35130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07046 B08256.46;18930 B08256.103;19896 B08256.51;20110 B08256.81;20219 B08256.52;23488 B08256.\
    96;23534 B08256.53;23656 B08256.82;23705 B08256.54;27445 B08256.104;27612 B08256.59;28435 B082\
    56.85;28666 B08256.60;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;27445 B0\
    8256.105;27612 B08256.67;28435 B08256.89;28666 B08256.68;32138 B08256.100;32230 B08256.69;3259\
    8 B08256.90;32730 B08256.70;29663 B08256.106;34917 B08256.75;34953 B08256.93;34995 B08256.76;3\
    3097 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07044 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (350029) 16777216, degreeTerms% "07044 1;07045 -\
    1;18060 -1;24482 -1;24702 -1;25064 -1;19041 -1;26007 -1;26102 -1;28155 -1;27445 -1;27612 -1;28\
    435 -1;28666 -1;32138 -1;32230 -1;32598 -1;32730 -1;20000 -1;28077 -1;30414 -1;34730 -1;20818 \
    -1;30316 -1;30516 -1;34897 -1;29663 -1;34917 -1;34953 -1;34995 -1;33097 -1;35037 -1;35079 -1;3\
    5130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07045 B08256.114;18060 B08256.107;24482 B08256.55;24702 B08256.83;25064 B08256.56;19041 B08256\
    .97;26007 B08256.57;26102 B08256.84;28155 B08256.58;27445 B08256.104;27612 B08256.59;28435 B08\
    256.85;28666 B08256.60;32138 B08256.98;32230 B08256.61;32598 B08256.86;32730 B08256.62;20000 B\
    08256.108;28077 B08256.71;30414 B08256.91;34730 B08256.72;20818 B08256.101;30316 B08256.73;305\
    16 B08256.92;34897 B08256.74;29663 B08256.106;34917 B08256.75;34953 B08256.93;34995 B08256.76;\
    33097 B08256.102;35037 B08256.77;35079 B08256.94;35130 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (350029) 16777216, degreeTerms% "07044 1;07045 -\
    1;18060 -1;24482 -1;24702 -1;25064 -1;19041 -1;26007 -1;26102 -1;28155 -1;27445 -1;27612 -1;28\
    435 -1;28666 -1;32138 -1;32230 -1;32598 -1;32730 -1;20000 -1;28077 -1;30414 -1;34730 -1;20818 \
    -1;30316 -1;30516 -1;34897 -1;29663 -1;34917 -1;34953 -1;34995 -1;33097 -1;35037 -1;35079 -1;3\
    5130 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-7896423) 67108864, degreeTerms% "00490 1;0049\
    1 -1;01345 -1;01733 -1;02575 -1;03157 -1;02711 -1;03241 -1;03132 -1;03617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00491 B08256.0;01345 B08256.1;02575 B08256.2;02711 B08256.110;03132 B08256.4;01733 B08256.5;03\
    157 B08256.6;03241 B08256.7;03617 B08256.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-605651) 16777216, degreeTerms% "00490 1;00493 \
    -1;01340 -1;01733 -1;02568 -1;03157 -1;02702 -1;03241 -1;03127 -1;03617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00493 B08256.0;01340 B08256.112;02568 B08256.11;02702 B08256.14;03127 B08256.12;01733 B08\
      256.5;03157 B08256.6;03241 B08256.7;03617 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-815347) 16777216, degreeTerms% "00490 1;00503 \
    -1;01296 -1;02575 -1;02568 -1;03157 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00503 B08256.0;01296 B08256.9;01713 B08256.10;02568 B08256.11;03127 B08256.12;02575 B08256.2;0\
    3132 B08256.4;03157 B08256.6;03617 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08288


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00490 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4042115) 33554432, degreeTerms% "00490 1;00496 \
    -1;01433 -1;02711 -1;02702 -1;03241 -1;01713 -1;03132 -1;03127 -1;03617 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00496 B08256.0;01433 B08256.13;01713 B08256.10;02702 B08256.14;03127 B08256.12;02711 B08256.11\
    0;03132 B08256.4;03241 B08256.7;03617 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2736205) 67108864, degreeTerms% "01331 1;01346 \
    -1;04087 -1;04337 -1;07260 -1;07804 -1;05519 -1;06683 -1;09891 -1;10517 -1;05575 -1;06730 -1;0\
    9940 -1;10573 -1;08372 -1;09259 -1;11034 -1;11442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01346 B08256.9;04087 B08256.15;04337 B08256.16;05519 B08256.17;06683 B08256.18;05575 B082\
      56.19;06730 B08256.20;08372 B08256.21;09259 B08256.22;07260 B08256.23;07804 B08256.24;09\
      891 B08256.25;10517 B08256.26;09940 B08256.27;10573 B08256.28;11034 B08256.29;11442 B082\
      56.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1507081) 67108864, degreeTerms% "01331 1;01341 \
    -1;04230 -1;04337 -1;07610 -1;07804 -1;06229 -1;06683 -1;10295 -1;10517 -1;06285 -1;06730 -1;1\
    0348 -1;10573 -1;09112 -1;09259 -1;11217 -1;11442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01341 B08256.9;04230 B08256.31;04337 B08256.16;06229 B08256.32;06683 B08256.18;06285 B082\
      56.33;06730 B08256.20;09112 B08256.34;09259 B08256.22;07610 B08256.35;07804 B08256.24;10\
      295 B08256.115;10517 B08256.26;10348 B08256.37;10573 B08256.28;11217 B08256.38;11442 B08\
      256.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (519095) 67108864, degreeTerms% "01331 1;0133\
    2 -1;07054 -1;07260 -1;07610 -1;07804 -1;09752 -1;09891 -1;10295 -1;10517 -1;09786 -1;0994\
    0 -1;10348 -1;10573 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01332 B08256.9;07054 B08256.39;07260 B08256.23;07610 B08256.35;07804 B08256.24;09752 B08256.11\
    6;09891 B08256.25;10295 B08256.115;10517 B08256.26;09786 B08256.41;09940 B08256.27;10348 B0825\
    6.37;10573 B08256.28;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-531391) 33554432, degreeTerms% "01331 1;01337 -\
    1;04996 -1;05519 -1;06229 -1;06683 -1;09752 -1;09891 -1;10295 -1;10517 -1;07416 -1;08372 -1;09\
    112 -1;09259 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01337 B08256.9;04996 B08256.118;05519 B08256.17;06229 B08256.32;06683 B08256.18;07416 B08256.4\
    4;08372 B08256.21;09112 B08256.34;09259 B08256.22;09752 B08256.116;09891 B08256.25;10295 B0825\
    6.115;10517 B08256.26;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01331 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (7803977) 67108864, degreeTerms% "01331 1;01334 -\
    1;05038 -1;05575 -1;06285 -1;06730 -1;09786 -1;09940 -1;10348 -1;10573 -1;07416 -1;08372 -1;09\
    112 -1;09259 -1;10943 -1;11034 -1;11217 -1;11442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01334 B08256.9;05038 B08256.45;05575 B08256.19;06285 B08256.33;06730 B08256.20;07416 B082\
      56.44;08372 B08256.21;09112 B08256.34;09259 B08256.22;09786 B08256.41;09940 B08256.27;10\
      348 B08256.37;10573 B08256.28;10943 B08256.117;11034 B08256.29;11217 B08256.38;11442 B08\
      256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (416093) 33554432, degreeTerms% "07050 1;0705\
    6 -1;16781 -1;17458 -1;18956 -1;20049 -1;19899 -1;20221 -1;23535 -1;23707 -1;24484 -1;2506\
    5 -1;26009 -1;28157 -1;27616 -1;28668 -1;32231 -1;32732 -1;24499 -1;25072 -1;26016 -1;2816\
    5 -1;27624 -1;28684 -1;32239 -1;32741 -1;28076 -1;34734 -1;30315 -1;34898 -1;34920 -1;3499\
    6 -1;35038 -1;35131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07056 B08256.46;16781 B08256.47;17458 B08256.48;18956 B08256.49;20049 B08256.50;19899 B08256.5\
    1;20221 B08256.52;23535 B08256.53;23707 B08256.54;24484 B08256.55;25065 B08256.56;26009 B08256\
    .57;28157 B08256.58;27616 B08256.59;28668 B08256.60;32231 B08256.61;32732 B08256.62;24499 B082\
    56.63;25072 B08256.64;26016 B08256.65;28165 B08256.66;27624 B08256.67;28684 B08256.68;32239 B0\
    8256.69;32741 B08256.70;28076 B08256.71;34734 B08256.72;30315 B08256.73;34898 B08256.74;34920 \
    B08256.75;34996 B08256.76;35038 B08256.77;35131 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-8338239) 33554432, degreeTerms% "07050 1;07\
    055 -1;17018 -1;17458 -1;18980 -1;20049 -1;20111 -1;20221 -1;23657 -1;23707 -1;24679 -1;25\
    065 -1;26088 -1;28157 -1;28437 -1;28668 -1;32600 -1;32732 -1;24693 -1;25072 -1;26095 -1;28\
    165 -1;28453 -1;28684 -1;32609 -1;32741 -1;30408 -1;34734 -1;30511 -1;34898 -1;34954 -1;34\
    996 -1;35080 -1;35131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07055 B08256.46;17018 B08256.79;17458 B08256.48;18980 B08256.80;20049 B08256.50;20111 B08256.8\
    1;20221 B08256.52;23657 B08256.82;23707 B08256.54;24679 B08256.83;25065 B08256.56;26088 B08256\
    .84;28157 B08256.58;28437 B08256.85;28668 B08256.60;32600 B08256.86;32732 B08256.62;24693 B082\
    56.87;25072 B08256.64;26095 B08256.88;28165 B08256.66;28453 B08256.89;28684 B08256.68;32609 B0\
    8256.90;32741 B08256.70;30408 B08256.91;34734 B08256.72;30511 B08256.92;34898 B08256.74;34954 \
    B08256.93;34996 B08256.76;35080 B08256.94;35131 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1098713) 33554432, degreeTerms% "07050 1;07054 -\
    1;17663 -1;18956 -1;18980 -1;20049 -1;23489 -1;23535 -1;23657 -1;23707 -1;19039 -1;26009 -1;26\
    088 -1;28157 -1;32138 -1;32231 -1;32600 -1;32732 -1;19051 -1;26016 -1;26095 -1;28165 -1;32144 \
    -1;32239 -1;32609 -1;32741 -1;20817 -1;30315 -1;30511 -1;34898 -1;33096 -1;35038 -1;35080 -1;3\
    5131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07054 B08256.46;17663 B08256.95;18956 B08256.49;18980 B08256.80;20049 B08256.50;23489 B08256.9\
    6;23535 B08256.53;23657 B08256.82;23707 B08256.54;19039 B08256.97;26009 B08256.57;26088 B08256\
    .84;28157 B08256.58;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;19051 B08\
    256.99;26016 B08256.65;26095 B08256.88;28165 B08256.66;32144 B08256.100;32239 B08256.69;32609 \
    B08256.90;32741 B08256.70;20817 B08256.101;30315 B08256.73;30511 B08256.92;34898 B08256.74;330\
    96 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2148831) 67108864, degreeTerms% "07050 1;07053 -\
    1;18932 -1;19899 -1;20111 -1;20221 -1;23489 -1;23535 -1;23657 -1;23707 -1;27445 -1;27616 -1;28\
    437 -1;28668 -1;32138 -1;32231 -1;32600 -1;32732 -1;27454 -1;27624 -1;28453 -1;28684 -1;32144 \
    -1;32239 -1;32609 -1;32741 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35038 -1;35080 -1;3\
    5131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07053 B08256.46;18932 B08256.103;19899 B08256.51;20111 B08256.81;20221 B08256.52;23489 B08256.\
    96;23535 B08256.53;23657 B08256.82;23707 B08256.54;27445 B08256.120;27616 B08256.59;28437 B082\
    56.85;28668 B08256.60;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;27454 B\
    08256.105;27624 B08256.67;28453 B08256.89;28684 B08256.68;32144 B08256.100;32239 B08256.69;326\
    09 B08256.90;32741 B08256.70;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;\
    33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1621351) 67108864, degreeTerms% "07050 1;07\
    052 -1;18056 -1;24484 -1;24679 -1;25065 -1;19039 -1;26009 -1;26088 -1;28157 -1;27445 -1;27\
    616 -1;28437 -1;28668 -1;32138 -1;32231 -1;32600 -1;32732 -1;19999 -1;28076 -1;30408 -1;34\
    734 -1;20817 -1;30315 -1;30511 -1;34898 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35\
    038 -1;35080 -1;35131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07052 B08256.46;18056 B08256.107;24484 B08256.55;24679 B08256.83;25065 B08256.56;19039 B08256.\
    97;26009 B08256.57;26088 B08256.84;28157 B08256.58;27445 B08256.120;27616 B08256.59;28437 B082\
    56.85;28668 B08256.60;32138 B08256.119;32231 B08256.61;32600 B08256.86;32732 B08256.62;19999 B\
    08256.108;28076 B08256.71;30408 B08256.91;34734 B08256.72;20817 B08256.101;30315 B08256.73;305\
    11 B08256.92;34898 B08256.74;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;\
    33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07050 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3475219) 67108864, degreeTerms% "07050 1;07\
    051 -1;18081 -1;24499 -1;24693 -1;25072 -1;19051 -1;26016 -1;26095 -1;28165 -1;27454 -1;27\
    624 -1;28453 -1;28684 -1;32144 -1;32239 -1;32609 -1;32741 -1;19999 -1;28076 -1;30408 -1;34\
    734 -1;20817 -1;30315 -1;30511 -1;34898 -1;29662 -1;34920 -1;34954 -1;34996 -1;33096 -1;35\
    038 -1;35080 -1;35131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07051 B08256.46;18081 B08256.109;24499 B08256.63;24693 B08256.87;25072 B08256.64;19051 B08256.\
    99;26016 B08256.65;26095 B08256.88;28165 B08256.66;27454 B08256.105;27624 B08256.67;28453 B082\
    56.89;28684 B08256.68;32144 B08256.100;32239 B08256.69;32609 B08256.90;32741 B08256.70;19999 B\
    08256.108;28076 B08256.71;30408 B08256.91;34734 B08256.72;20817 B08256.101;30315 B08256.73;305\
    11 B08256.92;34898 B08256.74;29662 B08256.106;34920 B08256.75;34954 B08256.93;34996 B08256.76;\
    33096 B08256.102;35038 B08256.77;35080 B08256.94;35131 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-27478303) 67108864, degreeTerms% "00514 1;0051\
    5 -1;01366 -1;01745 -1;02614 -1;03191 -1;02669 -1;03186 -1;03182 -1;03633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00515 B08256.0;01366 B08256.121;02669 B08256.2;02614 B08256.3;03182 B08256.122;01745 B08256.5;\
    03186 B08256.6;03191 B08256.123;03633 B08256.8"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2279469) 33554432, degreeTerms% "00514 1;0051\
    7 -1;01361 -1;01745 -1;02665 -1;03191 -1;02610 -1;03186 -1;03177 -1;03633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00517 B08256.0;01361 B08256.112;02610 B08256.11;02665 B08256.124;03177 B08256.12;01745 B08256.\
    5;03186 B08256.6;03191 B08256.123;03633 B08256.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-19209719) 67108864, degreeTerms% "00514 1;0051\
    9 -1;01357 -1;02614 -1;02665 -1;03191 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00519 B08256.0;01357 B08256.125;01741 B08256.10;02665 B08256.124;03177 B08256.12;02614 B08256.\
    3;03182 B08256.122;03191 B08256.123;03633 B08256.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00514 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5934067) 67108864, degreeTerms% "00514 1;0052\
    1 -1;01354 -1;02669 -1;02610 -1;03186 -1;01741 -1;03182 -1;03177 -1;03633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00521 B08256.126;01354 B08256.9;01741 B08256.10;02610 B08256.11;03177 B08256.12;02669 B08\
      256.2;03182 B08256.122;03186 B08256.6;03633 B08256.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08304


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-764087) 16777216, degreeTerms% "01352 1;01367 -\
    1;04093 -1;04343 -1;07266 -1;07811 -1;05533 -1;06697 -1;09898 -1;10524 -1;05561 -1;06723 -1;09\
    933 -1;10566 -1;08386 -1;09266 -1;11041 -1;11449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01367 B08256.9;04093 B08256.15;04343 B08256.16;05533 B08256.17;06697 B08256.18;05561 B082\
      56.19;06723 B08256.20;08386 B08256.21;09266 B08256.22;07266 B08256.23;07811 B08256.24;09\
      898 B08256.25;10524 B08256.26;09933 B08256.27;10566 B08256.28;11041 B08256.29;11449 B082\
      56.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7641833) 67108864, degreeTerms% "01352 1;01362 \
    -1;04235 -1;04343 -1;07614 -1;07811 -1;06243 -1;06697 -1;10302 -1;10524 -1;06271 -1;06723 -1;1\
    0341 -1;10566 -1;09119 -1;09266 -1;11224 -1;11449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01362 B08256.9;04235 B08256.31;04343 B08256.16;06243 B08256.32;06697 B08256.18;06271 B082\
      56.33;06723 B08256.20;09119 B08256.34;09266 B08256.22;07614 B08256.35;07811 B08256.24;10\
      302 B08256.115;10524 B08256.26;10341 B08256.37;10566 B08256.28;11224 B08256.38;11449 B08\
      256.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1285213) 16777216, degreeTerms% "01352 1;01353 \
    -1;07061 -1;07266 -1;07614 -1;07811 -1;09756 -1;09898 -1;10302 -1;10524 -1;09782 -1;09933 -1;1\
    0341 -1;10566 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01353 B08256.9;07061 B08256.39;07266 B08256.23;07614 B08256.35;07811 B08256.24;09756 B08256.12\
    7;09898 B08256.25;10302 B08256.115;10524 B08256.26;09782 B08256.41;09933 B08256.27;10341 B0825\
    6.37;10566 B08256.28;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B08256.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6932947) 67108864, degreeTerms% "01352 1;01358 -\
    1;05009 -1;05533 -1;06243 -1;06697 -1;09756 -1;09898 -1;10302 -1;10524 -1;07428 -1;08386 -1;09\
    119 -1;09266 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01358 B08256.9;05009 B08256.43;05533 B08256.17;06243 B08256.32;06697 B08256.18;07428 B082\
      56.44;08386 B08256.21;09119 B08256.34;09266 B08256.22;09756 B08256.127;09898 B08256.25;1\
      0302 B08256.115;10524 B08256.26;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B\
      08256.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01352 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1928251) 67108864, degreeTerms% "01352 1;01355 \
    -1;05027 -1;05561 -1;06271 -1;06723 -1;09782 -1;09933 -1;10341 -1;10566 -1;07428 -1;08386 -1;0\
    9119 -1;09266 -1;10953 -1;11041 -1;11224 -1;11449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01355 B08256.9;05027 B08256.45;05561 B08256.19;06271 B08256.33;06723 B08256.20;07428 B082\
      56.44;08386 B08256.21;09119 B08256.34;09266 B08256.22;09782 B08256.41;09933 B08256.27;10\
      341 B08256.37;10566 B08256.28;10953 B08256.117;11041 B08256.29;11224 B08256.38;11449 B08\
      256.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (23203) 33554432, degreeTerms% "07057 1;0706\
    3 -1;16782 -1;17459 -1;18957 -1;20050 -1;19900 -1;20222 -1;23536 -1;23708 -1;24486 -1;2506\
    7 -1;26011 -1;28158 -1;27617 -1;28669 -1;32232 -1;32733 -1;24497 -1;25071 -1;26014 -1;2816\
    4 -1;27623 -1;28683 -1;32238 -1;32740 -1;28079 -1;34735 -1;30318 -1;34899 -1;34921 -1;3499\
    7 -1;35039 -1;35132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07063 B08256.46;16782 B08256.47;17459 B08256.48;18957 B08256.49;20050 B08256.50;19900 B08256.5\
    1;20222 B08256.52;23536 B08256.53;23708 B08256.54;24486 B08256.55;25067 B08256.56;26011 B08256\
    .57;28158 B08256.58;27617 B08256.59;28669 B08256.60;32232 B08256.61;32733 B08256.62;24497 B082\
    56.63;25071 B08256.64;26014 B08256.65;28164 B08256.66;27623 B08256.67;28683 B08256.68;32238 B0\
    8256.69;32740 B08256.70;28079 B08256.71;34735 B08256.72;30318 B08256.73;34899 B08256.74;34921 \
    B08256.75;34997 B08256.76;35039 B08256.77;35132 B08256.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-341665) 1048576, degreeTerms% "07057 1;0706\
    2 -1;17019 -1;17459 -1;18981 -1;20050 -1;20112 -1;20222 -1;23658 -1;23708 -1;24692 -1;2506\
    7 -1;26093 -1;28158 -1;28438 -1;28669 -1;32601 -1;32733 -1;24680 -1;25071 -1;26090 -1;2816\
    4 -1;28452 -1;28683 -1;32608 -1;32740 -1;30411 -1;34735 -1;30513 -1;34899 -1;34955 -1;3499\
    7 -1;35081 -1;35132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07062 B08256.46;17019 B08256.128;17459 B08256.48;18981 B08256.129;20050 B08256.50;20112 B08256\
    .81;20222 B08256.52;23658 B08256.82;23708 B08256.54;24692 B08256.83;25067 B08256.56;26093 B082\
    56.84;28158 B08256.58;28438 B08256.85;28669 B08256.60;32601 B08256.86;32733 B08256.62;24680 B0\
    8256.87;25071 B08256.64;26090 B08256.88;28164 B08256.66;28452 B08256.89;28683 B08256.68;32608 \
    B08256.90;32740 B08256.70;30411 B08256.130;34735 B08256.72;30513 B08256.131;34899 B08256.74;34\
    955 B08256.93;34997 B08256.76;35081 B08256.94;35132 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (584971) 16777216, degreeTerms% "07057 1;0706\
    1 -1;17664 -1;18957 -1;18981 -1;20050 -1;23490 -1;23536 -1;23658 -1;23708 -1;19042 -1;2601\
    1 -1;26093 -1;28158 -1;32139 -1;32232 -1;32601 -1;32733 -1;19045 -1;26014 -1;26090 -1;2816\
    4 -1;32143 -1;32238 -1;32608 -1;32740 -1;20820 -1;30318 -1;30513 -1;34899 -1;33098 -1;3503\
    9 -1;35081 -1;35132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07061 B08256.46;17664 B08256.95;18957 B08256.49;18981 B08256.129;20050 B08256.50;23490 B08256.\
    96;23536 B08256.53;23658 B08256.82;23708 B08256.54;19042 B08256.97;26011 B08256.57;26093 B0825\
    6.84;28158 B08256.58;32139 B08256.98;32232 B08256.61;32601 B08256.86;32733 B08256.62;19045 B08\
    256.99;26014 B08256.65;26090 B08256.88;28164 B08256.66;32143 B08256.100;32238 B08256.69;32608 \
    B08256.90;32740 B08256.70;20820 B08256.101;30318 B08256.73;30513 B08256.131;34899 B08256.74;33\
    098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4643205) 67108864, degreeTerms% "07057 1;07060 -\
    1;18933 -1;19900 -1;20112 -1;20222 -1;23490 -1;23536 -1;23658 -1;23708 -1;27448 -1;27617 -1;28\
    438 -1;28669 -1;32139 -1;32232 -1;32601 -1;32733 -1;27453 -1;27623 -1;28452 -1;28683 -1;32143 \
    -1;32238 -1;32608 -1;32740 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;35039 -1;35081 -1;3\
    5132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07060 B08256.46;18933 B08256.103;19900 B08256.51;20112 B08256.81;20222 B08256.52;23490 B08256.\
    96;23536 B08256.53;23658 B08256.82;23708 B08256.54;27448 B08256.104;27617 B08256.59;28438 B082\
    56.85;28669 B08256.60;32139 B08256.98;32232 B08256.61;32601 B08256.86;32733 B08256.62;27453 B0\
    8256.105;27623 B08256.67;28452 B08256.89;28683 B08256.68;32143 B08256.100;32238 B08256.69;3260\
    8 B08256.90;32740 B08256.70;29665 B08256.106;34921 B08256.75;34955 B08256.93;34997 B08256.76;3\
    3098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (9125747) 67108864, degreeTerms% "07057 1;07059 -\
    1;18061 -1;24486 -1;24692 -1;25067 -1;19042 -1;26011 -1;26093 -1;28158 -1;27448 -1;27617 -1;28\
    438 -1;28669 -1;32139 -1;32232 -1;32601 -1;32733 -1;20001 -1;28079 -1;30411 -1;34735 -1;20820 \
    -1;30318 -1;30513 -1;34899 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;35039 -1;35081 -1;3\
    5132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07059 B08256.46;18061 B08256.107;24486 B08256.55;24692 B08256.83;25067 B08256.56;19042 B0\
      8256.97;26011 B08256.57;26093 B08256.84;28158 B08256.58;27448 B08256.104;27617 B08256.59\
      \x3b28438 B08256.85;28669 B08256.60;32139 B08256.98;32232 B08256.61;32601 B08256.86;3273\
      3 B08256.62;20001 B08256.108;28079 B08256.71;30411 B08256.130;34735 B08256.72;20820 B082\
      56.101;30318 B08256.73;30513 B08256.131;34899 B08256.74;29665 B08256.106;34921 B08256.75\
      \x3b34955 B08256.93;34997 B08256.76;33098 B08256.102;35039 B08256.77;35081 B08256.94;351\
      32 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07057 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-42275) 4194304, degreeTerms% "07057 1;0705\
    8 -1;18066 -1;24497 -1;24680 -1;25071 -1;19045 -1;26014 -1;26090 -1;28164 -1;27453 -1;2762\
    3 -1;28452 -1;28683 -1;32143 -1;32238 -1;32608 -1;32740 -1;20001 -1;28079 -1;30411 -1;3473\
    5 -1;20820 -1;30318 -1;30513 -1;34899 -1;29665 -1;34921 -1;34955 -1;34997 -1;33098 -1;3503\
    9 -1;35081 -1;35132 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07058 B08256.46;18066 B08256.109;24497 B08256.63;24680 B08256.87;25071 B08256.64;19045 B08256.\
    99;26014 B08256.65;26090 B08256.88;28164 B08256.66;27453 B08256.105;27623 B08256.67;28452 B082\
    56.89;28683 B08256.68;32143 B08256.100;32238 B08256.69;32608 B08256.90;32740 B08256.70;20001 B\
    08256.108;28079 B08256.71;30411 B08256.130;34735 B08256.72;20820 B08256.101;30318 B08256.73;30\
    513 B08256.131;34899 B08256.74;29665 B08256.106;34921 B08256.75;34955 B08256.93;34997 B08256.7\
    6;33098 B08256.102;35039 B08256.77;35081 B08256.94;35132 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2621249) 67108864, degreeTerms% "07064 1;0\
    7070 -1;16783 -1;17460 -1;18950 -1;20052 -1;19898 -1;20224 -1;23538 -1;23711 -1;24487 -1;2\
    5068 -1;26000 -1;28160 -1;27615 -1;28671 -1;32236 -1;32737 -1;24500 -1;25073 -1;26001 -1;2\
    8167 -1;27622 -1;28686 -1;32243 -1;32745 -1;28081 -1;34736 -1;30310 -1;34900 -1;34922 -1;3\
    4998 -1;35040 -1;35133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07070 B08256.46;16783 B08256.47;17460 B08256.48;18950 B08256.49;20052 B08256.50;19898 B08256.5\
    1;20224 B08256.52;23538 B08256.53;23711 B08256.54;24487 B08256.55;25068 B08256.56;26000 B08256\
    .57;28160 B08256.58;27615 B08256.59;28671 B08256.60;32236 B08256.61;32737 B08256.62;24500 B082\
    56.63;25073 B08256.64;26001 B08256.65;28167 B08256.66;27622 B08256.67;28686 B08256.68;32243 B0\
    8256.69;32745 B08256.70;28081 B08256.71;34736 B08256.72;30310 B08256.73;34900 B08256.74;34922 \
    B08256.75;34998 B08256.76;35040 B08256.77;35133 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1643307) 8388608, degreeTerms% "07064 1;07\
    069 -1;17030 -1;17460 -1;18976 -1;20052 -1;20114 -1;20224 -1;23661 -1;23711 -1;24703 -1;25\
    068 -1;26082 -1;28160 -1;28440 -1;28671 -1;32605 -1;32737 -1;24706 -1;25073 -1;26084 -1;28\
    167 -1;28455 -1;28686 -1;32613 -1;32745 -1;30404 -1;34736 -1;30501 -1;34900 -1;34956 -1;34\
    998 -1;35082 -1;35133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07069 B08256.46;17030 B08256.79;17460 B08256.48;18976 B08256.80;20052 B08256.50;20114 B08256.8\
    1;20224 B08256.52;23661 B08256.82;23711 B08256.54;24703 B08256.83;25068 B08256.56;26082 B08256\
    .84;28160 B08256.58;28440 B08256.85;28671 B08256.60;32605 B08256.86;32737 B08256.62;24706 B082\
    56.87;25073 B08256.64;26084 B08256.88;28167 B08256.66;28455 B08256.89;28686 B08256.68;32613 B0\
    8256.90;32745 B08256.70;30404 B08256.91;34736 B08256.72;30501 B08256.92;34900 B08256.74;34956 \
    B08256.93;34998 B08256.76;35082 B08256.94;35133 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1588199) 67108864, degreeTerms% "07064 1;0\
    7068 -1;17659 -1;18950 -1;18976 -1;20052 -1;23491 -1;23538 -1;23661 -1;23711 -1;19033 -1;2\
    6000 -1;26082 -1;28160 -1;32141 -1;32236 -1;32605 -1;32737 -1;19036 -1;26001 -1;26084 -1;2\
    8167 -1;32147 -1;32243 -1;32613 -1;32745 -1;20813 -1;30310 -1;30501 -1;34900 -1;33100 -1;3\
    5040 -1;35082 -1;35133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07068 B08256.46;17659 B08256.95;18950 B08256.49;18976 B08256.80;20052 B08256.50;23491 B08256.9\
    6;23538 B08256.53;23661 B08256.82;23711 B08256.54;19033 B08256.97;26000 B08256.57;26082 B08256\
    .84;28160 B08256.58;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;19036 B08\
    256.99;26001 B08256.65;26084 B08256.88;28167 B08256.66;32147 B08256.100;32243 B08256.69;32613 \
    B08256.90;32745 B08256.70;20813 B08256.101;30310 B08256.73;30501 B08256.92;34900 B08256.74;331\
    00 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (6418607) 67108864, degreeTerms% "07064 1;07\
    067 -1;18922 -1;19898 -1;20114 -1;20224 -1;23491 -1;23538 -1;23661 -1;23711 -1;27447 -1;27\
    615 -1;28440 -1;28671 -1;32141 -1;32236 -1;32605 -1;32737 -1;27452 -1;27622 -1;28455 -1;28\
    686 -1;32147 -1;32243 -1;32613 -1;32745 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35\
    040 -1;35082 -1;35133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07067 B08256.46;18922 B08256.103;19898 B08256.51;20114 B08256.81;20224 B08256.52;23491 B08256.\
    96;23538 B08256.53;23661 B08256.82;23711 B08256.54;27447 B08256.120;27615 B08256.59;28440 B082\
    56.85;28671 B08256.60;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;27452 B\
    08256.105;27622 B08256.67;28455 B08256.89;28686 B08256.68;32147 B08256.100;32243 B08256.69;326\
    13 B08256.90;32745 B08256.70;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;\
    33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (715755) 67108864, degreeTerms% "07064 1;07066 -\
    1;18059 -1;24487 -1;24703 -1;25068 -1;19033 -1;26000 -1;26082 -1;28160 -1;27447 -1;27615 -1;28\
    440 -1;28671 -1;32141 -1;32236 -1;32605 -1;32737 -1;20003 -1;28081 -1;30404 -1;34736 -1;20813 \
    -1;30310 -1;30501 -1;34900 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35040 -1;35082 -1;3\
    5133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07066 B08256.46;18059 B08256.107;24487 B08256.55;24703 B08256.83;25068 B08256.56;19033 B08256.\
    97;26000 B08256.57;26082 B08256.84;28160 B08256.58;27447 B08256.120;27615 B08256.59;28440 B082\
    56.85;28671 B08256.60;32141 B08256.119;32236 B08256.61;32605 B08256.86;32737 B08256.62;20003 B\
    08256.108;28081 B08256.71;30404 B08256.91;34736 B08256.72;20813 B08256.101;30310 B08256.73;305\
    01 B08256.92;34900 B08256.74;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;\
    33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08304
end
end

/- ENReplay.Batches.Degree.B0130 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08320


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07064 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (6307755) 67108864, degreeTerms% "07064 1;07065 -\
    1;18078 -1;24500 -1;24706 -1;25073 -1;19036 -1;26001 -1;26084 -1;28167 -1;27452 -1;27622 -1;28\
    455 -1;28686 -1;32147 -1;32243 -1;32613 -1;32745 -1;20003 -1;28081 -1;30404 -1;34736 -1;20813 \
    -1;30310 -1;30501 -1;34900 -1;29666 -1;34922 -1;34956 -1;34998 -1;33100 -1;35040 -1;35082 -1;3\
    5133 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07065 B08256.46;18078 B08256.109;24500 B08256.63;24706 B08256.87;25073 B08256.64;19036 B08256.\
    99;26001 B08256.65;26084 B08256.88;28167 B08256.66;27452 B08256.105;27622 B08256.67;28455 B082\
    56.89;28686 B08256.68;32147 B08256.100;32243 B08256.69;32613 B08256.90;32745 B08256.70;20003 B\
    08256.108;28081 B08256.71;30404 B08256.91;34736 B08256.72;20813 B08256.101;30310 B08256.73;305\
    01 B08256.92;34900 B08256.74;29666 B08256.106;34922 B08256.75;34956 B08256.93;34998 B08256.76;\
    33100 B08256.102;35040 B08256.77;35082 B08256.94;35133 B08256.78"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3682535) 33554432, degreeTerms% "00471 1;00472 \
    -1;01424 -1;01701 -1;02630 -1;03099 -1;02779 -1;03225 -1;03221 -1;03604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00472 B08256.0;01424 B08256.1;02630 B08256.2;02779 B08256.3;03221 B08256.132;01701 B08256.5;03\
    099 B08256.6;03225 B08256.7;03604 B08256.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4408493) 67108864, degreeTerms% "00471 1;00475 \
    -1;01282 -1;01701 -1;02555 -1;03099 -1;02626 -1;03225 -1;03090 -1;03604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00475 B08256.0;01282 B08256.112;02555 B08256.11;02626 B08256.14;03090 B08256.12;01701 B08\
      256.5;03099 B08256.6;03225 B08256.7;03604 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1049067) 33554432, degreeTerms% "00471 1;00482 \
    -1;01275 -1;02630 -1;02555 -1;03099 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00482 B08256.133;01275 B08256.9;01695 B08256.134;02555 B08256.11;03090 B08256.12;02630 B08256.\
    2;03221 B08256.132;03099 B08256.6;03604 B08256.8"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00471 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5251605) 67108864, degreeTerms% "00471 1;00480 \
    -1;01412 -1;02779 -1;02626 -1;03225 -1;01695 -1;03221 -1;03090 -1;03604 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00480 B08256.0;01412 B08256.13;01695 B08256.134;02626 B08256.14;03090 B08256.12;02779 B08\
      256.3;03221 B08256.132;03225 B08256.7;03604 B08256.8"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-24891) 2097152, degreeTerms% "01410 1;01425 -1;\
    04117 -1;04361 -1;07278 -1;07844 -1;05645 -1;06767 -1;10031 -1;10706 -1;05680 -1;06794 -1;1004\
    5 -1;10720 -1;08466 -1;09346 -1;11066 -1;11469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01425 B08256.9;04117 B08256.15;04361 B08256.16;05645 B08256.17;06767 B08256.18;05680 B082\
      56.19;06794 B08256.20;08466 B08256.21;09346 B08256.22;07278 B08256.23;07844 B08256.24;10\
      031 B08256.25;10706 B08256.26;10045 B08256.27;10720 B08256.28;11066 B08256.29;11469 B082\
      56.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-153867) 33554432, degreeTerms% "01410 1;01420 -\
    1;04211 -1;04361 -1;07598 -1;07844 -1;06334 -1;06767 -1;10375 -1;10706 -1;06383 -1;06794 -1;10\
    401 -1;10720 -1;09155 -1;09346 -1;11244 -1;11469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01420 B08256.9;04211 B08256.135;04361 B08256.16;06334 B08256.32;06767 B08256.18;06383 B08256.3\
    3;06794 B08256.20;09155 B08256.34;09346 B08256.22;07598 B08256.136;07844 B08256.24;10375 B0825\
    6.115;10706 B08256.26;10401 B08256.137;10720 B08256.28;11244 B08256.38;11469 B08256.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (200493) 67108864, degreeTerms% "01410 1;0141\
    1 -1;07075 -1;07278 -1;07598 -1;07844 -1;09763 -1;10031 -1;10375 -1;10706 -1;09794 -1;1004\
    5 -1;10401 -1;10720 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01411 B08256.9;07075 B08256.39;07278 B08256.23;07598 B08256.136;07844 B08256.24;09763 B08256.1\
    16;10031 B08256.25;10375 B08256.115;10706 B08256.26;09794 B08256.138;10045 B08256.27;10401 B08\
    256.137;10720 B08256.28;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B08256.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-560745) 16777216, degreeTerms% "01410 1;01416 -\
    1;05014 -1;05645 -1;06334 -1;06767 -1;09763 -1;10031 -1;10375 -1;10706 -1;07441 -1;08466 -1;09\
    155 -1;09346 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01416 B08256.9;05014 B08256.118;05645 B08256.17;06334 B08256.32;06767 B08256.18;07441 B08256.4\
    4;08466 B08256.21;09155 B08256.34;09346 B08256.22;09763 B08256.116;10031 B08256.25;10375 B0825\
    6.115;10706 B08256.26;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B08256.30"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01410 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (182949) 8388608, degreeTerms% "01410 1;01413 -1;\
    05063 -1;05680 -1;06383 -1;06794 -1;09794 -1;10045 -1;10401 -1;10720 -1;07441 -1;08466 -1;0915\
    5 -1;09346 -1;10959 -1;11066 -1;11244 -1;11469 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01413 B08256.9;05063 B08256.45;05680 B08256.19;06383 B08256.33;06794 B08256.20;07441 B082\
      56.44;08466 B08256.21;09155 B08256.34;09346 B08256.22;09794 B08256.138;10045 B08256.27;1\
      0401 B08256.137;10720 B08256.28;10959 B08256.117;11066 B08256.29;11244 B08256.38;11469 B\
      08256.30"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-308227) 16777216, degreeTerms% "07071 1;07\
    077 -1;16787 -1;17461 -1;18960 -1;20057 -1;19901 -1;20229 -1;23539 -1;23717 -1;24506 -1;25\
    075 -1;26021 -1;28175 -1;27626 -1;28694 -1;32244 -1;32753 -1;24513 -1;25080 -1;26026 -1;28\
    180 -1;27631 -1;28699 -1;32250 -1;32759 -1;28090 -1;34746 -1;30320 -1;34901 -1;34923 -1;34\
    999 -1;35041 -1;35134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07077 B08256.46;16787 B08256.47;17461 B08256.48;18960 B08256.49;20057 B08256.50;19901 B08256.1\
    39;20229 B08256.52;23539 B08256.53;23717 B08256.54;24506 B08256.55;25075 B08256.56;26021 B0825\
    6.57;28175 B08256.58;27626 B08256.140;28694 B08256.60;32244 B08256.61;32753 B08256.62;24513 B0\
    8256.63;25080 B08256.64;26026 B08256.65;28180 B08256.66;27631 B08256.141;28699 B08256.68;3225\
    0 B08256.69;32759 B08256.70;28090 B08256.71;34746 B08256.72;30320 B08256.73;34901 B08256.74;34\
    923 B08256.75;34999 B08256.76;35041 B08256.77;35134 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3172947) 67108864, degreeTerms% "07071 1;0\
    7076 -1;17014 -1;17461 -1;18977 -1;20057 -1;20109 -1;20229 -1;23655 -1;23717 -1;24675 -1;2\
    5075 -1;26085 -1;28175 -1;28463 -1;28694 -1;32621 -1;32753 -1;24690 -1;25080 -1;26091 -1;2\
    8180 -1;28468 -1;28699 -1;32627 -1;32759 -1;30406 -1;34746 -1;30510 -1;34901 -1;34957 -1;3\
    4999 -1;35083 -1;35134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07076 B08256.46;17014 B08256.79;17461 B08256.48;18977 B08256.80;20057 B08256.50;20109 B08256.1\
    42;20229 B08256.52;23655 B08256.143;23717 B08256.54;24675 B08256.83;25075 B08256.56;26085 B082\
    56.84;28175 B08256.58;28463 B08256.85;28694 B08256.60;32621 B08256.86;32753 B08256.62;24690 B0\
    8256.87;25080 B08256.64;26091 B08256.88;28180 B08256.66;28468 B08256.89;28699 B08256.68;32627 \
    B08256.90;32759 B08256.70;30406 B08256.91;34746 B08256.72;30510 B08256.92;34901 B08256.74;3495\
    7 B08256.93;34999 B08256.76;35083 B08256.94;35134 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1426133) 33554432, degreeTerms% "07071 1;07\
    075 -1;17665 -1;18960 -1;18977 -1;20057 -1;23493 -1;23539 -1;23655 -1;23717 -1;19043 -1;26\
    021 -1;26085 -1;28175 -1;32142 -1;32244 -1;32621 -1;32753 -1;19052 -1;26026 -1;26091 -1;28\
    180 -1;32148 -1;32250 -1;32627 -1;32759 -1;20821 -1;30320 -1;30510 -1;34901 -1;33103 -1;35\
    041 -1;35083 -1;35134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07075 B08256.46;17665 B08256.95;18960 B08256.49;18977 B08256.80;20057 B08256.50;23493 B08256.9\
    6;23539 B08256.53;23655 B08256.143;23717 B08256.54;19043 B08256.97;26021 B08256.57;26085 B0825\
    6.84;28175 B08256.58;32142 B08256.119;32244 B08256.61;32621 B08256.86;32753 B08256.62;19052 B0\
    8256.99;26026 B08256.65;26091 B08256.88;28180 B08256.66;32148 B08256.100;32250 B08256.69;3262\
    7 B08256.90;32759 B08256.70;20821 B08256.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;3\
    3103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-31073) 16777216, degreeTerms% "07071 1;07074 -\
    1;18936 -1;19901 -1;20109 -1;20229 -1;23493 -1;23539 -1;23655 -1;23717 -1;27449 -1;27626 -1;28\
    463 -1;28694 -1;32142 -1;32244 -1;32621 -1;32753 -1;27464 -1;27631 -1;28468 -1;28699 -1;32148 \
    -1;32250 -1;32627 -1;32759 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35041 -1;35083 -1;3\
    5134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07074 B08256.46;18936 B08256.103;19901 B08256.139;20109 B08256.142;20229 B08256.52;23493 B0825\
    6.96;23539 B08256.53;23655 B08256.143;23717 B08256.54;27449 B08256.120;27626 B08256.140;28463 \
    B08256.85;28694 B08256.60;32142 B08256.119;32244 B08256.61;32621 B08256.86;32753 B08256.62;274\
    64 B08256.105;27631 B08256.141;28468 B08256.89;28699 B08256.68;32148 B08256.100;32250 B08256.6\
    9;32627 B08256.90;32759 B08256.70;29669 B08256.144;34923 B08256.75;34957 B08256.93;34999 B0825\
    6.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1276945) 8388608, degreeTerms% "07071 1;07\
    073 -1;18062 -1;24506 -1;24675 -1;25075 -1;19043 -1;26021 -1;26085 -1;28175 -1;27449 -1;27\
    626 -1;28463 -1;28694 -1;32142 -1;32244 -1;32621 -1;32753 -1;20004 -1;28090 -1;30406 -1;34\
    746 -1;20821 -1;30320 -1;30510 -1;34901 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35\
    041 -1;35083 -1;35134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07073 B08256.46;18062 B08256.107;24506 B08256.55;24675 B08256.83;25075 B08256.56;19043 B0\
      8256.97;26021 B08256.57;26085 B08256.84;28175 B08256.58;27449 B08256.120;27626 B08256.14\
      0;28463 B08256.85;28694 B08256.60;32142 B08256.119;32244 B08256.61;32621 B08256.86;3275\
      3 B08256.62;20004 B08256.108;28090 B08256.71;30406 B08256.91;34746 B08256.72;20821 B0825\
      6.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;29669 B08256.144;34923 B08256.75;3\
      4957 B08256.93;34999 B08256.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B0\
      8256.78"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07071 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1225263) 16777216, degreeTerms% "07071 1;07\
    072 -1;18082 -1;24513 -1;24690 -1;25080 -1;19052 -1;26026 -1;26091 -1;28180 -1;27464 -1;27\
    631 -1;28468 -1;28699 -1;32148 -1;32250 -1;32627 -1;32759 -1;20004 -1;28090 -1;30406 -1;34\
    746 -1;20821 -1;30320 -1;30510 -1;34901 -1;29669 -1;34923 -1;34957 -1;34999 -1;33103 -1;35\
    041 -1;35083 -1;35134 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07072 B08256.46;18082 B08256.109;24513 B08256.63;24690 B08256.87;25080 B08256.64;19052 B0\
      8256.99;26026 B08256.65;26091 B08256.88;28180 B08256.66;27464 B08256.105;27631 B08256.14\
      1;28468 B08256.89;28699 B08256.68;32148 B08256.100;32250 B08256.69;32627 B08256.90;3275\
      9 B08256.70;20004 B08256.108;28090 B08256.71;30406 B08256.91;34746 B08256.72;20821 B0825\
      6.101;30320 B08256.73;30510 B08256.92;34901 B08256.74;29669 B08256.144;34923 B08256.75;3\
      4957 B08256.93;34999 B08256.76;33103 B08256.102;35041 B08256.77;35083 B08256.94;35134 B0\
      8256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08336


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4540003) 33554432, degreeTerms% "00495 1;00499 \
    -1;01441 -1;01717 -1;02706 -2;03136 -2;03237 -1;03620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00499 B08256.0;01441 B08256.13;01717 B08256.10;02706 B08256.14;03136 B08256.12;02706 B08256.11\
    0;03136 B08256.4;03237 B08256.145;03620 B08256.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-13153723) 67108864, degreeTerms% "00495 1;0050\
    6 -1;01300 -1;01717 -1;02571 -2;03136 -2;03148 -1;03620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00506 B08256.0;01300 B08256.9;01717 B08256.10;02571 B08256.11;03136 B08256.12;02571 B08256.2;0\
    3136 B08256.4;03148 B08256.6;03620 B08256.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00495 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 \
    -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00496 B08256.111;01333 B08256.112;02571 B08256.11;02706 B08256.14;03136 B08256.12;01727 B08256\
    .146;03148 B08256.6;03237 B08256.145;03620 B08256.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5142437) 67108864, degreeTerms% "00495 1;00496 \
    -1;01333 -1;02706 -1;02571 -1;03136 -1;01727 -1;03237 -1;03148 -1;03620 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1420645) 67108864, degreeTerms% "01431 1;01442 \
    -1;04123 -1;04367 -1;07283 -1;07850 -1;05659 -2;06780 -2;10038 -2;10713 -2;08473 -1;09353 -1;1\
    1072 -1;11476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01442 B08256.9;04123 B08256.15;04367 B08256.16;05659 B08256.17;06780 B08256.18;05659 B082\
      56.19;06780 B08256.20;08473 B08256.21;09353 B08256.22;07283 B08256.23;07850 B08256.24;10\
      038 B08256.25;10713 B08256.26;10038 B08256.27;10713 B08256.28;11072 B08256.29;11476 B082\
      56.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2124613) 67108864, degreeTerms% "01431 1;01438 \
    -1;04218 -1;04367 -1;07604 -1;07850 -1;06348 -2;06780 -2;10382 -2;10713 -2;09162 -1;09353 -1;1\
    1251 -1;11476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01438 B08256.9;04218 B08256.135;04367 B08256.16;06348 B08256.32;06780 B08256.18;06348 B08256.3\
    3;06780 B08256.20;09162 B08256.34;09353 B08256.22;07604 B08256.136;07850 B08256.24;10382 B0825\
    6.115;10713 B08256.26;10382 B08256.137;10713 B08256.28;11251 B08256.38;11476 B08256.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4553003) 67108864, degreeTerms% "01431 1;01432 \
    -1;07081 -1;07283 -1;07604 -1;07850 -1;09790 -2;10038 -2;10382 -2;10713 -2;10965 -1;11072 -1;1\
    1251 -1;11476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01432 B08256.9;07081 B08256.39;07283 B08256.23;07604 B08256.136;07850 B08256.24;09790 B08256.1\
    16;10038 B08256.25;10382 B08256.115;10713 B08256.26;09790 B08256.147;10038 B08256.27;10382 B08\
    256.137;10713 B08256.28;10965 B08256.117;11072 B08256.29;11251 B08256.38;11476 B08256.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01431 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (74287) 8388608, degreeTerms% "01431 1;01434 -1;0\
    5039 -1;05659 -1;06348 -1;06780 -1;09790 -1;10038 -1;10382 -1;10713 -1;07454 -1;08473 -1;0916\
    2 -1;09353 -1;10965 -1;11072 -1;11251 -1;11476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01434 B08256.113;05039 B08256.118;05659 B08256.17;06348 B08256.32;06780 B08256.18;07454 B08256\
    .44;08473 B08256.21;09162 B08256.34;09353 B08256.22;09790 B08256.116;10038 B08256.25;10382 B08\
    256.115;10713 B08256.26;10965 B08256.117;11072 B08256.29;11251 B08256.38;11476 B08256.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (74287) 8388608, degreeTerms% "01431 1;01434 -1;0\
    5039 -1;05659 -1;06348 -1;06780 -1;09790 -1;10038 -1;10382 -1;10713 -1;07454 -1;08473 -1;0916\
    2 -1;09353 -1;10965 -1;11072 -1;11251 -1;11476 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1189399) 33554432, degreeTerms% "07078 1;07083 \
    -1;16788 -1;17462 -1;18961 -1;20058 -1;19902 -1;20230 -1;23540 -1;23718 -1;24508 -2;25077 -2;2\
    6023 -2;28176 -2;27627 -2;28695 -2;32245 -2;32754 -2;28091 -1;34747 -1;30321 -1;34902 -1;3492\
    4 -1;35000 -1;35042 -1;35135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07083 B08256.46;16788 B08256.47;17462 B08256.48;18961 B08256.49;20058 B08256.50;19902 B08256.1\
    39;20230 B08256.52;23540 B08256.53;23718 B08256.54;24508 B08256.55;25077 B08256.56;26023 B0825\
    6.57;28176 B08256.58;27627 B08256.140;28695 B08256.60;32245 B08256.61;32754 B08256.62;24508 B0\
    8256.63;25077 B08256.64;26023 B08256.65;28176 B08256.66;27627 B08256.141;28695 B08256.68;3224\
    5 B08256.69;32754 B08256.70;28091 B08256.71;34747 B08256.72;30321 B08256.73;34902 B08256.74;34\
    924 B08256.75;35000 B08256.76;35042 B08256.77;35135 B08256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5582437) 33554432, degreeTerms% "07078 1;0\
    7082 -1;17015 -1;17462 -1;18978 -1;20058 -1;20110 -1;20230 -1;23656 -1;23718 -1;24677 -2;2\
    5077 -2;26086 -2;28176 -2;28464 -2;28695 -2;32622 -2;32754 -2;30409 -1;34747 -1;30512 -1;3\
    4902 -1;34958 -1;35000 -1;35084 -1;35135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07082 B08256.46;17015 B08256.79;17462 B08256.48;18978 B08256.80;20058 B08256.50;20110 B08256.1\
    42;20230 B08256.52;23656 B08256.143;23718 B08256.54;24677 B08256.83;25077 B08256.56;26086 B082\
    56.84;28176 B08256.58;28464 B08256.85;28695 B08256.60;32622 B08256.86;32754 B08256.62;24677 B0\
    8256.87;25077 B08256.64;26086 B08256.88;28176 B08256.66;28464 B08256.89;28695 B08256.68;32622 \
    B08256.90;32754 B08256.70;30409 B08256.91;34747 B08256.72;30512 B08256.92;34902 B08256.74;3495\
    8 B08256.93;35000 B08256.76;35084 B08256.94;35135 B08256.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1946443) 16777216, degreeTerms% "07078 1;0\
    7081 -1;17666 -1;18961 -1;18978 -1;20058 -1;23494 -1;23540 -1;23656 -1;23718 -1;19046 -2;2\
    6023 -2;26086 -2;28176 -2;32144 -2;32245 -2;32622 -2;32754 -2;20822 -1;30321 -1;30512 -1;3\
    4902 -1;33104 -1;35042 -1;35084 -1;35135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07081 B08256.46;17666 B08256.95;18961 B08256.49;18978 B08256.80;20058 B08256.50;23494 B08256.9\
    6;23540 B08256.53;23656 B08256.143;23718 B08256.54;19046 B08256.97;26023 B08256.57;26086 B0825\
    6.84;28176 B08256.58;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;19046 B0\
    8256.99;26023 B08256.65;26086 B08256.88;28176 B08256.66;32144 B08256.148;32245 B08256.69;3262\
    2 B08256.90;32754 B08256.70;20822 B08256.101;30321 B08256.73;30512 B08256.92;34902 B08256.74;3\
    3104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (4974167) 67108864, degreeTerms% "07078 1;07080 \
    -1;18937 -1;19902 -1;20110 -1;20230 -1;23494 -1;23540 -1;23656 -1;23718 -1;27454 -2;27627 -2;2\
    8464 -2;28695 -2;32144 -2;32245 -2;32622 -2;32754 -2;29670 -1;34924 -1;34958 -1;35000 -1;3310\
    4 -1;35042 -1;35084 -1;35135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07080 B08256.46;18937 B08256.103;19902 B08256.139;20110 B08256.142;20230 B08256.52;23494 B0825\
    6.96;23540 B08256.53;23656 B08256.143;23718 B08256.54;27454 B08256.120;27627 B08256.140;28464 \
    B08256.85;28695 B08256.60;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;274\
    54 B08256.149;27627 B08256.141;28464 B08256.89;28695 B08256.68;32144 B08256.148;32245 B08256.6\
    9;32622 B08256.90;32754 B08256.70;29670 B08256.144;34924 B08256.75;34958 B08256.93;35000 B0825\
    6.76;33104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07078 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-50185) 4194304, degreeTerms% "07078 1;0707\
    9 -1;18067 -1;24508 -1;24677 -1;25077 -1;19046 -1;26023 -1;26086 -1;28176 -1;27454 -1;2762\
    7 -1;28464 -1;28695 -1;32144 -1;32245 -1;32622 -1;32754 -1;20006 -1;28091 -1;30409 -1;3474\
    7 -1;20822 -1;30321 -1;30512 -1;34902 -1;29670 -1;34924 -1;34958 -1;35000 -1;33104 -1;3504\
    2 -1;35084 -1;35135 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07079 B08256.114;18067 B08256.107;24508 B08256.55;24677 B08256.83;25077 B08256.56;19046 B08256\
    .97;26023 B08256.57;26086 B08256.84;28176 B08256.58;27454 B08256.120;27627 B08256.140;28464 B0\
    8256.85;28695 B08256.60;32144 B08256.119;32245 B08256.61;32622 B08256.86;32754 B08256.62;2000\
    6 B08256.108;28091 B08256.71;30409 B08256.91;34747 B08256.72;20822 B08256.101;30321 B08256.73;\
    30512 B08256.92;34902 B08256.74;29670 B08256.144;34924 B08256.75;34958 B08256.93;35000 B08256.\
    76;33104 B08256.102;35042 B08256.77;35084 B08256.94;35135 B08256.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-50185) 4194304, degreeTerms% "07078 1;0707\
    9 -1;18067 -1;24508 -1;24677 -1;25077 -1;19046 -1;26023 -1;26086 -1;28176 -1;27454 -1;2762\
    7 -1;28464 -1;28695 -1;32144 -1;32245 -1;32622 -1;32754 -1;20006 -1;28091 -1;30409 -1;3474\
    7 -1;20822 -1;30321 -1;30512 -1;34902 -1;29670 -1;34924 -1;34958 -1;35000 -1;33104 -1;3504\
    2 -1;35084 -1;35135 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7211361) 33554432, degreeTerms% "07084 1;0\
    7090 -1;16789 -1;17463 -1;18952 -1;20060 -1;19903 -1;20232 -1;23542 -1;23721 -1;24509 -1;2\
    5078 -1;26003 -1;28178 -1;27629 -1;28697 -1;32249 -1;32758 -1;24514 -1;25081 -1;26005 -1;2\
    8182 -1;27632 -1;28701 -1;32254 -1;32763 -1;28093 -1;34748 -1;30311 -1;34903 -1;34925 -1;3\
    5001 -1;35043 -1;35136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07090 B08256.46;16789 B08256.47;17463 B08256.48;18952 B08256.49;20060 B08256.50;19903 B08256.1\
    39;20232 B08256.52;23542 B08256.53;23721 B08256.54;24509 B08256.55;25078 B08256.56;26003 B0825\
    6.57;28178 B08256.58;27629 B08256.140;28697 B08256.60;32249 B08256.61;32758 B08256.62;24514 B0\
    8256.63;25081 B08256.64;26005 B08256.65;28182 B08256.66;27632 B08256.141;28701 B08256.68;3225\
    4 B08256.69;32763 B08256.70;28093 B08256.71;34748 B08256.72;30311 B08256.73;34903 B08256.74;34\
    925 B08256.75;35001 B08256.76;35043 B08256.77;35136 B08256.78"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08352


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-10267545) 67108864, degreeTerms% "07084 1;0\
    7089 -1;17020 -1;17463 -1;18974 -1;20060 -1;20113 -1;20232 -1;23660 -1;23721 -1;24681 -1;2\
    5078 -1;26079 -1;28178 -1;28466 -1;28697 -1;32626 -1;32758 -1;24694 -1;25081 -1;26080 -1;2\
    8182 -1;28470 -1;28701 -1;32631 -1;32763 -1;30403 -1;34748 -1;30500 -1;34903 -1;34959 -1;3\
    5001 -1;35085 -1;35136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07089 B08256.46;17020 B08256.79;17463 B08256.48;18974 B08256.80;20060 B08256.50;20113 B08256.1\
    42;20232 B08256.52;23660 B08256.143;23721 B08256.54;24681 B08256.83;25078 B08256.56;26079 B082\
    56.84;28178 B08256.58;28466 B08256.85;28697 B08256.60;32626 B08256.86;32758 B08256.62;24694 B0\
    8256.87;25081 B08256.64;26080 B08256.88;28182 B08256.66;28470 B08256.89;28701 B08256.68;32631 \
    B08256.90;32763 B08256.70;30403 B08256.91;34748 B08256.72;30500 B08256.92;34903 B08256.74;3495\
    9 B08256.93;35001 B08256.76;35085 B08256.94;35136 B08256.78"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (8953273) 33554432, degreeTerms% "07084 1;07088 -\
    1;17660 -1;18952 -1;18974 -1;20060 -1;23495 -1;23542 -1;23660 -1;23721 -1;19034 -1;26003 -1;26\
    079 -1;28178 -1;32146 -1;32249 -1;32626 -1;32758 -1;19037 -1;26005 -1;26080 -1;28182 -1;32150 \
    -1;32254 -1;32631 -1;32763 -1;20814 -1;30311 -1;30500 -1;34903 -1;33106 -1;35043 -1;35085 -1;3\
    5136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07088 B08256.46;17660 B08256.95;18952 B08256.49;18974 B08256.80;20060 B08256.50;23495 B08256.9\
    6;23542 B08256.53;23660 B08256.143;23721 B08256.54;19034 B08256.97;26003 B08256.57;26079 B0825\
    6.84;28178 B08256.58;32146 B08256.119;32249 B08256.61;32626 B08256.86;32758 B08256.62;19037 B0\
    8256.99;26005 B08256.65;26080 B08256.88;28182 B08256.66;32150 B08256.148;32254 B08256.69;3263\
    1 B08256.90;32763 B08256.70;20814 B08256.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;3\
    3106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3420167) 33554432, degreeTerms% "07084 1;07\
    087 -1;18924 -1;19903 -1;20113 -1;20232 -1;23495 -1;23542 -1;23660 -1;23721 -1;27451 -1;27\
    629 -1;28466 -1;28697 -1;32146 -1;32249 -1;32626 -1;32758 -1;27463 -1;27632 -1;28470 -1;28\
    701 -1;32150 -1;32254 -1;32631 -1;32763 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35\
    043 -1;35085 -1;35136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07087 B08256.46;18924 B08256.103;19903 B08256.139;20113 B08256.142;20232 B08256.52;23495 B0825\
    6.96;23542 B08256.53;23660 B08256.143;23721 B08256.54;27451 B08256.120;27629 B08256.140;28466 \
    B08256.85;28697 B08256.60;32146 B08256.119;32249 B08256.61;32626 B08256.86;32758 B08256.62;274\
    63 B08256.149;27632 B08256.141;28470 B08256.89;28701 B08256.68;32150 B08256.148;32254 B08256.6\
    9;32631 B08256.90;32763 B08256.70;29671 B08256.144;34925 B08256.75;34959 B08256.93;35001 B0825\
    6.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B08256.78"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (7117345) 67108864, degreeTerms% "07084 1;07086 -\
    1;18065 -1;24509 -1;24681 -1;25078 -1;19034 -1;26003 -1;26079 -1;28178 -1;27451 -1;27629 -1;28\
    466 -1;28697 -1;32146 -1;32249 -1;32626 -1;32758 -1;20009 -1;28093 -1;30403 -1;34748 -1;20814 \
    -1;30311 -1;30500 -1;34903 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35043 -1;35085 -1;3\
    5136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07086 B08256.46;18065 B08256.107;24509 B08256.55;24681 B08256.83;25078 B08256.56;19034 B0\
      8256.97;26003 B08256.57;26079 B08256.84;28178 B08256.58;27451 B08256.120;27629 B08256.14\
      0;28466 B08256.85;28697 B08256.60;32146 B08256.119;32249 B08256.61;32626 B08256.86;3275\
      8 B08256.62;20009 B08256.108;28093 B08256.71;30403 B08256.91;34748 B08256.72;20814 B0825\
      6.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;29671 B08256.144;34925 B08256.75;3\
      4959 B08256.93;35001 B08256.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B0\
      8256.78"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07084 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (7312361) 33554432, degreeTerms% "07084 1;07085 -\
    1;18079 -1;24514 -1;24694 -1;25081 -1;19037 -1;26005 -1;26080 -1;28182 -1;27463 -1;27632 -1;28\
    470 -1;28701 -1;32150 -1;32254 -1;32631 -1;32763 -1;20009 -1;28093 -1;30403 -1;34748 -1;20814 \
    -1;30311 -1;30500 -1;34903 -1;29671 -1;34925 -1;34959 -1;35001 -1;33106 -1;35043 -1;35085 -1;3\
    5136 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07085 B08256.46;18079 B08256.109;24514 B08256.63;24694 B08256.87;25081 B08256.64;19037 B0\
      8256.99;26005 B08256.65;26080 B08256.88;28182 B08256.66;27463 B08256.149;27632 B08256.14\
      1;28470 B08256.89;28701 B08256.68;32150 B08256.148;32254 B08256.69;32631 B08256.90;3276\
      3 B08256.70;20009 B08256.108;28093 B08256.71;30403 B08256.91;34748 B08256.72;20814 B0825\
      6.101;30311 B08256.73;30500 B08256.92;34903 B08256.74;29671 B08256.144;34925 B08256.75;3\
      4959 B08256.93;35001 B08256.76;33106 B08256.102;35043 B08256.77;35085 B08256.94;35136 B0\
      8256.78"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1639579) 33554432, degreeTerms% "07091 1;07096 \
    -1;16790 -1;17464 -1;18949 -1;20063 -1;19901 -1;20235 -1;23545 -1;23727 -1;24515 -2;25083 -2;2\
    5999 -2;28187 -2;27631 -2;28706 -2;32264 -2;32773 -2;28098 -1;34749 -1;30309 -1;34904 -1;3492\
    6 -1;35002 -1;35044 -1;35137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07096 B08256.46;16790 B08256.47;17464 B08256.48;18949 B08256.49;20063 B08256.50;19901 B08256.5\
    1;20235 B08256.52;23545 B08256.53;23727 B08256.54;24515 B08256.55;25083 B08256.56;25999 B08256\
    .57;28187 B08256.58;27631 B08256.59;28706 B08256.60;32264 B08256.61;32773 B08256.62;24515 B082\
    56.63;25083 B08256.64;25999 B08256.65;28187 B08256.66;27631 B08256.67;28706 B08256.68;32264 B0\
    8256.69;32773 B08256.70;28098 B08256.71;34749 B08256.72;30309 B08256.73;34904 B08256.74;34926 \
    B08256.75;35002 B08256.76;35044 B08256.77;35137 B08256.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-7157071) 67108864, degreeTerms% "07091 1;07095 \
    -1;17031 -1;17464 -1;18973 -1;20063 -1;20115 -1;20235 -1;23664 -1;23727 -1;24708 -2;25083 -2;2\
    6078 -2;28187 -2;28475 -2;28706 -2;32641 -2;32773 -2;30402 -1;34749 -1;30498 -1;34904 -1;3496\
    0 -1;35002 -1;35086 -1;35137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07095 B08256.46;17031 B08256.79;17464 B08256.48;18973 B08256.80;20063 B08256.50;20115 B08256.1\
    42;20235 B08256.52;23664 B08256.143;23727 B08256.54;24708 B08256.83;25083 B08256.56;26078 B082\
    56.84;28187 B08256.58;28475 B08256.85;28706 B08256.60;32641 B08256.86;32773 B08256.62;24708 B0\
    8256.87;25083 B08256.64;26078 B08256.88;28187 B08256.66;28475 B08256.89;28706 B08256.68;32641 \
    B08256.90;32773 B08256.70;30402 B08256.91;34749 B08256.72;30498 B08256.92;34904 B08256.74;3496\
    0 B08256.93;35002 B08256.76;35086 B08256.94;35137 B08256.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1143621) 67108864, degreeTerms% "07091 1;07094 -\
    1;17657 -1;18949 -1;18973 -1;20063 -1;23497 -1;23545 -1;23664 -1;23727 -1;19032 -2;25999 -2;26\
    078 -2;28187 -2;32153 -2;32264 -2;32641 -2;32773 -2;20812 -1;30309 -1;30498 -1;34904 -1;33113 \
    -1;35044 -1;35086 -1;35137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07094 B08256.46;17657 B08256.95;18949 B08256.49;18973 B08256.80;20063 B08256.50;23497 B08256.9\
    6;23545 B08256.53;23664 B08256.143;23727 B08256.54;19032 B08256.97;25999 B08256.57;26078 B0825\
    6.84;28187 B08256.58;32153 B08256.119;32264 B08256.61;32641 B08256.86;32773 B08256.62;19032 B0\
    8256.99;25999 B08256.65;26078 B08256.88;28187 B08256.66;32153 B08256.148;32264 B08256.69;3264\
    1 B08256.90;32773 B08256.70;20812 B08256.101;30309 B08256.73;30498 B08256.92;34904 B08256.74;3\
    3113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B08256.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (393443) 4194304, degreeTerms% "07091 1;0709\
    3 -1;18920 -1;19901 -1;20115 -1;20235 -1;23497 -1;23545 -1;23664 -1;23727 -1;27461 -2;2763\
    1 -2;28475 -2;28706 -2;32153 -2;32264 -2;32641 -2;32773 -2;29673 -1;34926 -1;34960 -1;3500\
    2 -1;33113 -1;35044 -1;35086 -1;35137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07093 B08256.46;18920 B08256.103;19901 B08256.51;20115 B08256.142;20235 B08256.52;23497 B08256\
    .96;23545 B08256.53;23664 B08256.143;23727 B08256.54;27461 B08256.120;27631 B08256.59;28475 B0\
    8256.85;28706 B08256.60;32153 B08256.119;32264 B08256.61;32641 B08256.86;32773 B08256.62;2746\
    1 B08256.149;27631 B08256.67;28475 B08256.89;28706 B08256.68;32153 B08256.148;32264 B08256.69;\
    32641 B08256.90;32773 B08256.70;29673 B08256.144;34926 B08256.75;34960 B08256.93;35002 B08256.\
    76;33113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B08256.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨922, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07091 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-449899) 8388608, degreeTerms% "07091 1;0709\
    2 -1;18077 -1;24515 -1;24708 -1;25083 -1;19032 -1;25999 -1;26078 -1;28187 -1;27461 -1;2763\
    1 -1;28475 -1;28706 -1;32153 -1;32264 -1;32641 -1;32773 -1;20012 -1;28098 -1;30402 -1;3474\
    9 -1;20812 -1;30309 -1;30498 -1;34904 -1;29673 -1;34926 -1;34960 -1;35002 -1;33113 -1;3504\
    4 -1;35086 -1;35137 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07092 B08256.114;18077 B08256.107;24515 B08256.55;24708 B08256.83;25083 B08256.56;19032 B\
      08256.97;25999 B08256.57;26078 B08256.84;28187 B08256.58;27461 B08256.120;27631 B08256.5\
      9;28475 B08256.85;28706 B08256.60;32153 B08256.119;32264 B08256.61;32641 B08256.86;3277\
      3 B08256.62;20012 B08256.108;28098 B08256.71;30402 B08256.91;34749 B08256.72;20812 B0825\
      6.101;30309 B08256.73;30498 B08256.92;34904 B08256.74;29673 B08256.144;34926 B08256.75;3\
      4960 B08256.93;35002 B08256.76;33113 B08256.102;35044 B08256.77;35086 B08256.94;35137 B0\
      8256.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-449899) 8388608, degreeTerms% "07091 1;07092 -\
    1;18077 -1;24515 -1;24708 -1;25083 -1;19032 -1;25999 -1;26078 -1;28187 -1;27461 -1;27631 -1;28\
    475 -1;28706 -1;32153 -1;32264 -1;32641 -1;32773 -1;20012 -1;28098 -1;30402 -1;34749 -1;20812 \
    -1;30309 -1;30498 -1;34904 -1;29673 -1;34926 -1;34960 -1;35002 -1;33113 -1;35044 -1;35086 -1;3\
    5137 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1580591) 33554432, degreeTerms% "00530 1;0053\
    4 -1;01457 -1;01755 -1;02800 -2;03281 -2;03531 -1;03648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00534 B08256.150;01457 B08256.151;01755 B08256.152;02800 B08256.153;03281 B08256.154;02800 B08\
    256.155;03281 B08256.156;03531 B08256.157;03648 B08256.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-39705) 2097152, degreeTerms% "00530 1;0053\
    7 -1;01453 -1;01755 -1;02795 -2;03281 -2;03527 -1;03648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00537 B08256.150;01453 B08256.159;01755 B08256.152;02795 B08256.160;03281 B08256.154;02795 B08\
    256.161;03281 B08256.156;03527 B08256.162;03648 B08256.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00530 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -\
    1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00531 B08256.163;02208 B08256.164;02795 B08256.160;02800 B08256.153;03281 B08256.154;03265 B08\
    256.165;03527 B08256.162;03531 B08256.157;03648 B08256.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-141481) 8388608, degreeTerms% "00530 1;00531 -\
    1;02208 -1;02800 -1;02795 -1;03281 -1;03265 -1;03531 -1;03527 -1;03648 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-198201) 33554432, degreeTerms% "01447 1;01458 \
    -1;04128 -1;04373 -1;07299 -1;07869 -1;05687 -2;06812 -2;10053 -2;10728 -2;08479 -1;09359 -1;1\
    1302 -1;11637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01458 B08256.159;04128 B08256.166;04373 B08256.167;05687 B08256.168;06812 B08256.169;05687 B08\
    256.170;06812 B08256.171;08479 B08256.172;09359 B08256.173;07299 B08256.174;07869 B08256.175;1\
    0053 B08256.176;10728 B08256.177;10053 B08256.178;10728 B08256.179;11302 B08256.180;11637 B082\
    56.181"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08368


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-948099) 67108864, degreeTerms% "01447 1;01454 -\
    1;04256 -1;04373 -1;07629 -1;07869 -1;06404 -2;06812 -2;10413 -2;10728 -2;09179 -1;09359 -1;11\
    482 -1;11637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01454 B08256.159;04256 B08256.182;04373 B08256.167;06404 B08256.183;06812 B08256.169;06404 B08\
    256.184;06812 B08256.171;09179 B08256.185;09359 B08256.173;07629 B08256.186;07869 B08256.175;1\
    0413 B08256.187;10728 B08256.177;10413 B08256.188;10728 B08256.179;11482 B08256.189;11637 B082\
    56.181"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1836713) 67108864, degreeTerms% "01447 1;01448 \
    -1;07100 -1;07299 -1;07629 -1;07869 -1;09801 -2;10053 -2;10413 -2;10728 -2;11077 -1;11302 -1;1\
    1482 -1;11637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01448 B08256.159;07100 B08256.190;07299 B08256.174;07629 B08256.186;07869 B08256.175;09801 B08\
    256.191;10053 B08256.176;10413 B08256.187;10728 B08256.177;09801 B08256.192;10053 B08256.178;1\
    0413 B08256.188;10728 B08256.179;11077 B08256.193;11302 B08256.180;11482 B08256.189;11637 B082\
    56.181"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01447 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-134929) 67108864, degreeTerms% "01447 1;01450 -\
    1;05263 -1;05687 -1;06404 -1;06812 -1;09801 -1;10053 -1;10413 -1;10728 -1;08393 -1;08479 -1;09\
    179 -1;09359 -1;11077 -1;11302 -1;11482 -1;11637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01450 B08256.194;05263 B08256.195;05687 B08256.168;06404 B08256.183;06812 B08256.169;08393 B08\
    256.196;08479 B08256.172;09179 B08256.185;09359 B08256.173;09801 B08256.191;10053 B08256.176;1\
    0413 B08256.187;10728 B08256.177;11077 B08256.193;11302 B08256.180;11482 B08256.189;11637 B082\
    56.181"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-134929) 67108864, degreeTerms% "01447 1;01450 -\
    1;05263 -1;05687 -1;06404 -1;06812 -1;09801 -1;10053 -1;10413 -1;10728 -1;08393 -1;08479 -1;09\
    179 -1;09359 -1;11077 -1;11302 -1;11482 -1;11637 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-619829) 67108864, degreeTerms% "07097 1;07102 -\
    1;16791 -1;17465 -1;19422 -1;20064 -1;19904 -1;20236 -1;23547 -1;23728 -1;24516 -2;25086 -2;26\
    569 -2;28190 -2;27635 -2;28709 -2;32265 -2;32774 -2;34685 -1;34750 -1;34871 -1;35169 -1;34969 \
    -1;35225 -1;35325 -1;35437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07102 B08256.197;16791 B08256.198;17465 B08256.199;19422 B08256.200;20064 B08256.201;19904 B08\
    256.202;20236 B08256.203;23547 B08256.204;23728 B08256.205;24516 B08256.206;25086 B08256.207;2\
    6569 B08256.208;28190 B08256.209;27635 B08256.210;28709 B08256.211;32265 B08256.212;32774 B082\
    56.213;24516 B08256.214;25086 B08256.215;26569 B08256.216;28190 B08256.217;27635 B08256.218;28\
    709 B08256.219;32265 B08256.220;32774 B08256.221;34685 B08256.222;34750 B08256.223;34871 B0825\
    6.224;35169 B08256.225;34969 B08256.226;35225 B08256.227;35325 B08256.228;35437 B08256.229"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-797681) 67108864, degreeTerms% "07097 1;07101 -\
    1;17032 -1;17465 -1;19453 -1;20064 -1;20117 -1;20236 -1;23666 -1;23728 -1;24711 -2;25086 -2;26\
    624 -2;28190 -2;28478 -2;28709 -2;32642 -2;32774 -2;34716 -1;34750 -1;35138 -1;35169 -1;35194 \
    -1;35225 -1;35376 -1;35437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07101 B08256.197;17032 B08256.230;17465 B08256.199;19453 B08256.231;20064 B08256.201;20117 B08\
    256.232;20236 B08256.203;23666 B08256.233;23728 B08256.205;24711 B08256.234;25086 B08256.207;2\
    6624 B08256.235;28190 B08256.209;28478 B08256.236;28709 B08256.211;32642 B08256.237;32774 B082\
    56.213;24711 B08256.238;25086 B08256.215;26624 B08256.239;28190 B08256.217;28478 B08256.240;28\
    709 B08256.219;32642 B08256.241;32774 B08256.221;34716 B08256.242;34750 B08256.223;35138 B0825\
    6.243;35169 B08256.225;35194 B08256.244;35225 B08256.227;35376 B08256.245;35437 B08256.229"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-901053) 67108864, degreeTerms% "07097 1;07100 -\
    1;17742 -1;19422 -1;19453 -1;20064 -1;23501 -1;23547 -1;23666 -1;23728 -1;22748 -2;26569 -2;26\
    624 -2;28190 -2;32155 -2;32265 -2;32642 -2;32774 -2;30518 -1;34871 -1;35138 -1;35169 -1;35274 \
    -1;35325 -1;35376 -1;35437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07100 B08256.197;17742 B08256.246;19422 B08256.200;19453 B08256.231;20064 B08256.201;23501 B08\
    256.247;23547 B08256.204;23666 B08256.233;23728 B08256.205;22748 B08256.248;26569 B08256.208;2\
    6624 B08256.235;28190 B08256.209;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B082\
    56.213;22748 B08256.250;26569 B08256.216;26624 B08256.239;28190 B08256.217;32155 B08256.251;32\
    265 B08256.220;32642 B08256.241;32774 B08256.221;30518 B08256.252;34871 B08256.224;35138 B0825\
    6.243;35169 B08256.225;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1142511) 33554432, degreeTerms% "07097 1;07099 \
    -1;19391 -1;19904 -1;20117 -1;20236 -1;23501 -1;23547 -1;23666 -1;23728 -1;27510 -2;27635 -2;2\
    8478 -2;28709 -2;32155 -2;32265 -2;32642 -2;32774 -2;34927 -1;34969 -1;35194 -1;35225 -1;3527\
    4 -1;35325 -1;35376 -1;35437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07099 B08256.197;19391 B08256.254;19904 B08256.202;20117 B08256.232;20236 B08256.203;23501 B08\
    256.247;23547 B08256.204;23666 B08256.233;23728 B08256.205;27510 B08256.255;27635 B08256.210;2\
    8478 B08256.236;28709 B08256.211;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B082\
    56.213;27510 B08256.256;27635 B08256.218;28478 B08256.240;28709 B08256.219;32155 B08256.251;32\
    265 B08256.220;32642 B08256.241;32774 B08256.221;34927 B08256.257;34969 B08256.226;35194 B0825\
    6.244;35225 B08256.227;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07097 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-181845) 33554432, degreeTerms% "07097 1;07098 -\
    1;21852 -1;24516 -1;24711 -1;25086 -1;22748 -1;26569 -1;26624 -1;28190 -1;27510 -1;27635 -1;28\
    478 -1;28709 -1;32155 -1;32265 -1;32642 -1;32774 -1;28100 -1;34685 -1;34716 -1;34750 -1;30518 \
    -1;34871 -1;35138 -1;35169 -1;34927 -1;34969 -1;35194 -1;35225 -1;35274 -1;35325 -1;35376 -1;3\
    5437 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07098 B08256.258;21852 B08256.259;24516 B08256.206;24711 B08256.234;25086 B08256.207;22748 B08\
    256.248;26569 B08256.208;26624 B08256.235;28190 B08256.209;27510 B08256.255;27635 B08256.210;2\
    8478 B08256.236;28709 B08256.211;32155 B08256.249;32265 B08256.212;32642 B08256.237;32774 B082\
    56.213;28100 B08256.260;34685 B08256.222;34716 B08256.242;34750 B08256.223;30518 B08256.252;34\
    871 B08256.224;35138 B08256.243;35169 B08256.225;34927 B08256.257;34969 B08256.226;35194 B0825\
    6.244;35225 B08256.227;35274 B08256.253;35325 B08256.228;35376 B08256.245;35437 B08256.229"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-181845) 33554432, degreeTerms% "07097 1;07098 -\
    1;21852 -1;24516 -1;24711 -1;25086 -1;22748 -1;26569 -1;26624 -1;28190 -1;27510 -1;27635 -1;28\
    478 -1;28709 -1;32155 -1;32265 -1;32642 -1;32774 -1;28100 -1;34685 -1;34716 -1;34750 -1;30518 \
    -1;34871 -1;35138 -1;35169 -1;34927 -1;34969 -1;35194 -1;35225 -1;35274 -1;35325 -1;35376 -1;3\
    5437 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-366453) 67108864, degreeTerms% "01484 1;01495 \
    -1;04140 -1;04384 -1;07305 -1;07881 -1;05713 -2;06831 -2;10072 -2;10747 -2;08495 -1;09377 -1;1\
    1315 -1;11650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01495 B08256.159;04140 B08256.261;04384 B08256.167;05713 B08256.168;06831 B08256.169;05713 B08\
    256.170;06831 B08256.171;08495 B08256.172;09377 B08256.173;07305 B08256.262;07881 B08256.175;1\
    0072 B08256.176;10747 B08256.177;10072 B08256.178;10747 B08256.179;11315 B08256.180;11650 B082\
    56.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (371713) 67108864, degreeTerms% "01484 1;01491 -\
    1;04267 -1;04384 -1;07633 -1;07881 -1;06425 -2;06831 -2;10427 -2;10747 -2;09192 -1;09377 -1;11\
    495 -1;11650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01491 B08256.159;04267 B08256.182;04384 B08256.167;06425 B08256.183;06831 B08256.169;06425 B08\
    256.184;06831 B08256.171;09192 B08256.185;09377 B08256.173;07633 B08256.186;07881 B08256.175;1\
    0427 B08256.187;10747 B08256.177;10427 B08256.188;10747 B08256.179;11495 B08256.189;11650 B082\
    56.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-346849) 67108864, degreeTerms% "01484 1;01485 \
    -1;07106 -1;07305 -1;07633 -1;07881 -1;09815 -2;10072 -2;10427 -2;10747 -2;11090 -1;11315 -1;1\
    1495 -1;11650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01485 B08256.159;07106 B08256.190;07305 B08256.262;07633 B08256.186;07881 B08256.175;09815 B08\
    256.191;10072 B08256.176;10427 B08256.187;10747 B08256.177;09815 B08256.192;10072 B08256.178;1\
    0427 B08256.188;10747 B08256.179;11090 B08256.193;11315 B08256.180;11495 B08256.189;11650 B082\
    56.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01484 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-8117) 67108864, degreeTerms% "01484 1;0148\
    7 -1;05277 -1;05713 -1;06425 -1;06831 -1;09815 -1;10072 -1;10427 -1;10747 -1;08399 -1;0849\
    5 -1;09192 -1;09377 -1;11090 -1;11315 -1;11495 -1;11650 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01487 B08256.194;05277 B08256.195;05713 B08256.168;06425 B08256.183;06831 B08256.169;08399 B08\
    256.196;08495 B08256.172;09192 B08256.185;09377 B08256.173;09815 B08256.191;10072 B08256.176;1\
    0427 B08256.187;10747 B08256.177;11090 B08256.193;11315 B08256.180;11495 B08256.189;11650 B082\
    56.181"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-8117) 67108864, degreeTerms% "01484 1;0148\
    7 -1;05277 -1;05713 -1;06425 -1;06831 -1;09815 -1;10072 -1;10427 -1;10747 -1;08399 -1;0849\
    5 -1;09192 -1;09377 -1;11090 -1;11315 -1;11495 -1;11650 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-32291) 8388608, degreeTerms% "07103 1;0710\
    8 -1;16792 -1;17466 -1;19407 -1;20065 -1;19905 -1;20238 -1;23548 -1;23730 -1;24518 -2;2508\
    7 -2;26545 -2;28191 -2;27638 -2;28712 -2;32267 -2;32776 -2;34687 -1;34752 -1;34872 -1;3517\
    0 -1;34970 -1;35226 -1;35326 -1;35438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07108 B08256.197;16792 B08256.198;17466 B08256.199;19407 B08256.200;20065 B08256.201;19905 B08\
    256.202;20238 B08256.203;23548 B08256.204;23730 B08256.205;24518 B08256.206;25087 B08256.207;2\
    6545 B08256.208;28191 B08256.209;27638 B08256.210;28712 B08256.211;32267 B08256.212;32776 B082\
    56.213;24518 B08256.214;25087 B08256.215;26545 B08256.216;28191 B08256.217;27638 B08256.218;28\
    712 B08256.219;32267 B08256.220;32776 B08256.221;34687 B08256.222;34752 B08256.223;34872 B0825\
    6.224;35170 B08256.225;34970 B08256.226;35226 B08256.227;35326 B08256.228;35438 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08368
end
end

/- ENReplay.Batches.Degree.B0131 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows08384


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (169359) 67108864, degreeTerms% "07103 1;0710\
    7 -1;17035 -1;17466 -1;19438 -1;20065 -1;20118 -1;20238 -1;23667 -1;23730 -1;24715 -2;2508\
    7 -2;26600 -2;28191 -2;28480 -2;28712 -2;32643 -2;32776 -2;34717 -1;34752 -1;35139 -1;3517\
    0 -1;35195 -1;35226 -1;35377 -1;35438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07107 B08256.197;17035 B08256.230;17466 B08256.199;19438 B08256.231;20065 B08256.201;20118 B08\
    256.232;20238 B08256.203;23667 B08256.233;23730 B08256.205;24715 B08256.234;25087 B08256.207;2\
    6600 B08256.235;28191 B08256.209;28480 B08256.236;28712 B08256.211;32643 B08256.237;32776 B082\
    56.213;24715 B08256.238;25087 B08256.215;26600 B08256.239;28191 B08256.217;28480 B08256.240;28\
    712 B08256.219;32643 B08256.241;32776 B08256.221;34717 B08256.242;34752 B08256.223;35139 B0825\
    6.243;35170 B08256.225;35195 B08256.244;35226 B08256.227;35377 B08256.245;35438 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (207399) 67108864, degreeTerms% "07103 1;0710\
    6 -1;17734 -1;19407 -1;19438 -1;20065 -1;23502 -1;23548 -1;23667 -1;23730 -1;22715 -2;2654\
    5 -2;26600 -2;28191 -2;32156 -2;32267 -2;32643 -2;32776 -2;30491 -1;34872 -1;35139 -1;3517\
    0 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07106 B08256.197;17734 B08256.246;19407 B08256.200;19438 B08256.231;20065 B08256.201;23502 B08\
    256.247;23548 B08256.204;23667 B08256.233;23730 B08256.205;22715 B08256.248;26545 B08256.208;2\
    6600 B08256.235;28191 B08256.209;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B082\
    56.213;22715 B08256.250;26545 B08256.216;26600 B08256.239;28191 B08256.217;32156 B08256.251;32\
    267 B08256.220;32643 B08256.241;32776 B08256.221;30491 B08256.252;34872 B08256.224;35139 B0825\
    6.243;35170 B08256.225;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (580555) 67108864, degreeTerms% "07103 1;0710\
    5 -1;19393 -1;19905 -1;20118 -1;20238 -1;23502 -1;23548 -1;23667 -1;23730 -1;27513 -2;2763\
    8 -2;28480 -2;28712 -2;32156 -2;32267 -2;32643 -2;32776 -2;34928 -1;34970 -1;35195 -1;3522\
    6 -1;35275 -1;35326 -1;35377 -1;35438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07105 B08256.197;19393 B08256.254;19905 B08256.202;20118 B08256.232;20238 B08256.203;23502 B08\
    256.247;23548 B08256.204;23667 B08256.233;23730 B08256.205;27513 B08256.255;27638 B08256.210;2\
    8480 B08256.236;28712 B08256.211;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B082\
    56.213;27513 B08256.256;27638 B08256.218;28480 B08256.240;28712 B08256.219;32156 B08256.251;32\
    267 B08256.220;32643 B08256.241;32776 B08256.221;34928 B08256.257;34970 B08256.226;35195 B0825\
    6.244;35226 B08256.227;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07103 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-334841) 67108864, degreeTerms% "07103 1;07104 -\
    1;21845 -1;24518 -1;24715 -1;25087 -1;22715 -1;26545 -1;26600 -1;28191 -1;27513 -1;27638 -1;28\
    480 -1;28712 -1;32156 -1;32267 -1;32643 -1;32776 -1;28097 -1;34687 -1;34717 -1;34752 -1;30491 \
    -1;34872 -1;35139 -1;35170 -1;34928 -1;34970 -1;35195 -1;35226 -1;35275 -1;35326 -1;35377 -1;3\
    5438 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07104 B08256.258;21845 B08256.259;24518 B08256.206;24715 B08256.234;25087 B08256.207;22715 B08\
    256.248;26545 B08256.208;26600 B08256.235;28191 B08256.209;27513 B08256.255;27638 B08256.210;2\
    8480 B08256.236;28712 B08256.211;32156 B08256.249;32267 B08256.212;32643 B08256.237;32776 B082\
    56.213;28097 B08256.260;34687 B08256.222;34717 B08256.242;34752 B08256.223;30491 B08256.252;34\
    872 B08256.224;35139 B08256.243;35170 B08256.225;34928 B08256.257;34970 B08256.226;35195 B0825\
    6.244;35226 B08256.227;35275 B08256.253;35326 B08256.228;35377 B08256.245;35438 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-334841) 67108864, degreeTerms% "07103 1;07104 -\
    1;21845 -1;24518 -1;24715 -1;25087 -1;22715 -1;26545 -1;26600 -1;28191 -1;27513 -1;27638 -1;28\
    480 -1;28712 -1;32156 -1;32267 -1;32643 -1;32776 -1;28097 -1;34687 -1;34717 -1;34752 -1;30491 \
    -1;34872 -1;35139 -1;35170 -1;34928 -1;34970 -1;35195 -1;35226 -1;35275 -1;35326 -1;35377 -1;3\
    5438 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1272653) 33554432, degreeTerms% "00560 1;00570 \
    -1;01477 -1;01770 -1;02815 -1;03301 -1;02855 -1;03318 -1;03557 -1;03680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00570 B08256.150;01477 B08256.159;01770 B08256.152;02815 B08256.160;03301 B08256.154;02855 B08\
    256.161;03318 B08256.156;03557 B08256.263;03680 B08256.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-350537) 8388608, degreeTerms% "00560 1;0056\
    6 -1;01509 -1;01770 -1;02871 -1;03301 -1;02892 -1;03318 -1;03571 -1;03680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00566 B08256.150;01509 B08256.151;01770 B08256.152;02871 B08256.153;03301 B08256.154;02892 B08\
    256.155;03318 B08256.156;03571 B08256.157;03680 B08256.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2257261) 67108864, degreeTerms% "00560 1;00563 \
    -1;02096 -1;02815 -1;02871 -1;03301 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00563 B08256.150;02096 B08256.164;02815 B08256.160;02871 B08256.153;03301 B08256.154;03203 B08\
    256.165;03557 B08256.263;03571 B08256.157;03680 B08256.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00560 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4796641) 67108864, degreeTerms% "00560 1;00561 \
    -1;02228 -1;02855 -1;02892 -1;03318 -1;03203 -1;03557 -1;03571 -1;03680 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00561 B08256.150;02228 B08256.264;02855 B08256.161;02892 B08256.155;03318 B08256.156;03203 B08\
    256.165;03557 B08256.263;03571 B08256.157;03680 B08256.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-318673) 16777216, degreeTerms% "01463 1;01478 -\
    1;04133 -1;04378 -1;07311 -1;07888 -1;05694 -1;06818 -1;10065 -1;10740 -1;05706 -1;06825 -1;10\
    079 -1;10754 -1;08490 -1;09370 -1;11308 -1;11643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01478 B08256.159;04133 B08256.166;04378 B08256.167;05694 B08256.168;06818 B08256.169;05706 B08\
    256.170;06825 B08256.171;08490 B08256.265;09370 B08256.173;07311 B08256.174;07888 B08256.175;1\
    0065 B08256.176;10740 B08256.177;10079 B08256.178;10754 B08256.179;11308 B08256.180;11643 B082\
    56.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-130051) 67108864, degreeTerms% "01463 1;01473 \
    -1;04260 -1;04378 -1;07640 -1;07888 -1;06411 -1;06818 -1;10420 -1;10740 -1;06418 -1;06825 -1;1\
    0434 -1;10754 -1;09185 -1;09370 -1;11488 -1;11643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01473 B08256.159;04260 B08256.182;04378 B08256.167;06411 B08256.183;06818 B08256.169;06418 B08\
    256.184;06825 B08256.171;09185 B08256.185;09370 B08256.173;07640 B08256.186;07888 B08256.175;1\
    0420 B08256.187;10740 B08256.177;10434 B08256.188;10754 B08256.179;11488 B08256.189;11643 B082\
    56.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2085) 8388608, degreeTerms% "01463 1;01464 -1;0\
    7113 -1;07311 -1;07640 -1;07888 -1;09808 -1;10065 -1;10420 -1;10740 -1;09822 -1;10079 -1;1043\
    4 -1;10754 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01464 B08256.159;07113 B08256.190;07311 B08256.174;07640 B08256.186;07888 B08256.175;09808 B08\
    256.191;10065 B08256.176;10420 B08256.187;10740 B08256.177;09822 B08256.192;10079 B08256.178;1\
    0434 B08256.188;10754 B08256.179;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B082\
    56.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-399965) 67108864, degreeTerms% "01463 1;01469 \
    -1;05221 -1;05694 -1;06411 -1;06818 -1;09808 -1;10065 -1;10420 -1;10740 -1;08351 -1;08490 -1;0\
    9185 -1;09370 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01469 B08256.159;05221 B08256.195;05694 B08256.168;06411 B08256.183;06818 B08256.169;08351 B08\
    256.196;08490 B08256.265;09185 B08256.185;09370 B08256.173;09808 B08256.191;10065 B08256.176;1\
    0420 B08256.187;10740 B08256.177;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B082\
    56.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01463 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-689981) 67108864, degreeTerms% "01463 1;01466 \
    -1;05270 -1;05706 -1;06418 -1;06825 -1;09822 -1;10079 -1;10434 -1;10754 -1;08351 -1;08490 -1;0\
    9185 -1;09370 -1;11083 -1;11308 -1;11488 -1;11643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01466 B08256.159;05270 B08256.266;05706 B08256.170;06418 B08256.184;06825 B08256.171;08351 B08\
    256.196;08490 B08256.265;09185 B08256.185;09370 B08256.173;09822 B08256.192;10079 B08256.178;1\
    0434 B08256.188;10754 B08256.179;11083 B08256.193;11308 B08256.180;11488 B08256.189;11643 B082\
    56.181"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1371561) 33554432, degreeTerms% "07109 1;0\
    7115 -1;16793 -1;17467 -1;19423 -1;20067 -1;19906 -1;20239 -1;23549 -1;23731 -1;24517 -1;2\
    5088 -1;26570 -1;28193 -1;27637 -1;28711 -1;32268 -1;32777 -1;24520 -1;25089 -1;26572 -1;2\
    8194 -1;27639 -1;28713 -1;32269 -1;32778 -1;34688 -1;34753 -1;34873 -1;35171 -1;34971 -1;3\
    5227 -1;35327 -1;35439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07115 B08256.197;16793 B08256.198;17467 B08256.199;19423 B08256.200;20067 B08256.201;19906 B08\
    256.202;20239 B08256.203;23549 B08256.204;23731 B08256.205;24517 B08256.206;25088 B08256.207;2\
    6570 B08256.208;28193 B08256.209;27637 B08256.210;28711 B08256.211;32268 B08256.212;32777 B082\
    56.213;24520 B08256.214;25089 B08256.215;26572 B08256.216;28194 B08256.217;27639 B08256.218;28\
    713 B08256.219;32269 B08256.220;32778 B08256.221;34688 B08256.267;34753 B08256.223;34873 B0825\
    6.224;35171 B08256.225;34971 B08256.226;35227 B08256.227;35327 B08256.228;35439 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (284467) 67108864, degreeTerms% "07109 1;07114 -\
    1;17036 -1;17467 -1;19456 -1;20067 -1;20119 -1;20239 -1;23668 -1;23731 -1;24716 -1;25088 -1;26\
    628 -1;28193 -1;28479 -1;28711 -1;32644 -1;32777 -1;24717 -1;25089 -1;26629 -1;28194 -1;28481 \
    -1;28713 -1;32645 -1;32778 -1;34718 -1;34753 -1;35140 -1;35171 -1;35196 -1;35227 -1;35378 -1;3\
    5439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07114 B08256.197;17036 B08256.230;17467 B08256.199;19456 B08256.231;20067 B08256.201;20119 B08\
    256.232;20239 B08256.203;23668 B08256.233;23731 B08256.205;24716 B08256.234;25088 B08256.207;2\
    6628 B08256.235;28193 B08256.209;28479 B08256.236;28711 B08256.211;32644 B08256.237;32777 B082\
    56.213;24717 B08256.238;25089 B08256.215;26629 B08256.239;28194 B08256.217;28481 B08256.240;28\
    713 B08256.219;32645 B08256.241;32778 B08256.221;34718 B08256.242;34753 B08256.223;35140 B0825\
    6.243;35171 B08256.225;35196 B08256.244;35227 B08256.227;35378 B08256.245;35439 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08400


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1286419) 33554432, degreeTerms% "07109 1;07\
    113 -1;17743 -1;19423 -1;19456 -1;20067 -1;23503 -1;23549 -1;23668 -1;23731 -1;22736 -1;26\
    570 -1;26628 -1;28193 -1;32157 -1;32268 -1;32644 -1;32777 -1;22749 -1;26572 -1;26629 -1;28\
    194 -1;32158 -1;32269 -1;32645 -1;32778 -1;30509 -1;34873 -1;35140 -1;35171 -1;35276 -1;35\
    327 -1;35378 -1;35439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07113 B08256.197;17743 B08256.246;19423 B08256.200;19456 B08256.231;20067 B08256.201;23503 B08\
    256.247;23549 B08256.204;23668 B08256.233;23731 B08256.205;22736 B08256.248;26570 B08256.208;2\
    6628 B08256.235;28193 B08256.209;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B082\
    56.213;22749 B08256.250;26572 B08256.216;26629 B08256.239;28194 B08256.217;32158 B08256.251;32\
    269 B08256.220;32645 B08256.241;32778 B08256.221;30509 B08256.252;34873 B08256.224;35140 B0825\
    6.243;35171 B08256.225;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2480151) 33554432, degreeTerms% "07109 1;07\
    112 -1;19392 -1;19906 -1;20119 -1;20239 -1;23503 -1;23549 -1;23668 -1;23731 -1;27511 -1;27\
    637 -1;28479 -1;28711 -1;32157 -1;32268 -1;32644 -1;32777 -1;27512 -1;27639 -1;28481 -1;28\
    713 -1;32158 -1;32269 -1;32645 -1;32778 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;35\
    327 -1;35378 -1;35439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07112 B08256.197;19392 B08256.254;19906 B08256.202;20119 B08256.232;20239 B08256.203;23503 B08\
    256.247;23549 B08256.204;23668 B08256.233;23731 B08256.205;27511 B08256.255;27637 B08256.210;2\
    8479 B08256.236;28711 B08256.211;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B082\
    56.213;27512 B08256.256;27639 B08256.218;28481 B08256.240;28713 B08256.219;32158 B08256.251;32\
    269 B08256.220;32645 B08256.241;32778 B08256.221;34929 B08256.257;34971 B08256.226;35196 B0825\
    6.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2828103) 67108864, degreeTerms% "07109 1;07\
    111 -1;21827 -1;24517 -1;24716 -1;25088 -1;22736 -1;26570 -1;26628 -1;28193 -1;27511 -1;27\
    637 -1;28479 -1;28711 -1;32157 -1;32268 -1;32644 -1;32777 -1;28082 -1;34688 -1;34718 -1;34\
    753 -1;30509 -1;34873 -1;35140 -1;35171 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;35\
    327 -1;35378 -1;35439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07111 B08256.197;21827 B08256.259;24517 B08256.206;24716 B08256.234;25088 B08256.207;22736 B08\
    256.248;26570 B08256.208;26628 B08256.235;28193 B08256.209;27511 B08256.255;27637 B08256.210;2\
    8479 B08256.236;28711 B08256.211;32157 B08256.249;32268 B08256.212;32644 B08256.237;32777 B082\
    56.213;28082 B08256.260;34688 B08256.267;34718 B08256.242;34753 B08256.223;30509 B08256.252;34\
    873 B08256.224;35140 B08256.243;35171 B08256.225;34929 B08256.257;34971 B08256.226;35196 B0825\
    6.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07109 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (27565) 33554432, degreeTerms% "07109 1;0711\
    0 -1;21853 -1;24520 -1;24717 -1;25089 -1;22749 -1;26572 -1;26629 -1;28194 -1;27512 -1;2763\
    9 -1;28481 -1;28713 -1;32158 -1;32269 -1;32645 -1;32778 -1;28082 -1;34688 -1;34718 -1;3475\
    3 -1;30509 -1;34873 -1;35140 -1;35171 -1;34929 -1;34971 -1;35196 -1;35227 -1;35276 -1;3532\
    7 -1;35378 -1;35439 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07110 B08256.197;21853 B08256.268;24520 B08256.214;24717 B08256.238;25089 B08256.215;22749 B08\
    256.250;26572 B08256.216;26629 B08256.239;28194 B08256.217;27512 B08256.256;27639 B08256.218;2\
    8481 B08256.240;28713 B08256.219;32158 B08256.251;32269 B08256.220;32645 B08256.241;32778 B082\
    56.221;28082 B08256.260;34688 B08256.267;34718 B08256.242;34753 B08256.223;30509 B08256.252;34\
    873 B08256.224;35140 B08256.243;35171 B08256.225;34929 B08256.257;34971 B08256.226;35196 B0825\
    6.244;35227 B08256.227;35276 B08256.253;35327 B08256.228;35378 B08256.245;35439 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2374691) 67108864, degreeTerms% "00550 1;00556 \
    -1;01514 -1;01766 -1;02876 -1;03296 -1;02897 -1;03314 -1;03576 -1;03675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00556 B08256.150;01514 B08256.151;01766 B08256.152;02876 B08256.153;03296 B08256.154;02897 B08\
    256.155;03314 B08256.156;03576 B08256.157;03675 B08256.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-452873) 16777216, degreeTerms% "00550 1;00566 -\
    1;01472 -1;01766 -1;02810 -1;03296 -1;02850 -1;03314 -1;03551 -1;03675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00566 B08256.150;01472 B08256.159;01766 B08256.152;02810 B08256.269;03296 B08256.154;02850 B08\
    256.161;03314 B08256.156;03551 B08256.263;03675 B08256.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2786615) 67108864, degreeTerms% "00550 1;00553 \
    -1;02092 -1;02876 -1;02810 -1;03296 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00553 B08256.150;02092 B08256.164;02810 B08256.269;02876 B08256.153;03296 B08256.154;03200 B08\
    256.165;03551 B08256.263;03576 B08256.157;03675 B08256.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00550 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1923447) 33554432, degreeTerms% "00550 1;00551 \
    -1;02224 -1;02897 -1;02850 -1;03314 -1;03200 -1;03576 -1;03551 -1;03675 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00551 B08256.150;02224 B08256.264;02850 B08256.161;02897 B08256.155;03314 B08256.156;03200 B08\
    256.165;03551 B08256.263;03576 B08256.157;03675 B08256.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-528277) 33554432, degreeTerms% "01500 1;01515 -\
    1;04145 -1;04389 -1;07317 -1;07901 -1;05720 -1;06837 -1;10086 -1;10768 -1;05727 -1;06844 -1;10\
    093 -1;10775 -1;08501 -1;09389 -1;11334 -1;11674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01515 B08256.159;04145 B08256.166;04389 B08256.167;05720 B08256.168;06837 B08256.169;05727 B08\
    256.170;06844 B08256.171;08501 B08256.172;09389 B08256.173;07317 B08256.174;07901 B08256.175;1\
    0086 B08256.176;10768 B08256.177;10093 B08256.178;10775 B08256.179;11334 B08256.180;11674 B082\
    56.181"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (374891) 33554432, degreeTerms% "01500 1;0151\
    0 -1;04261 -1;04389 -1;07641 -1;07901 -1;06432 -1;06837 -1;10448 -1;10768 -1;06446 -1;0684\
    4 -1;10455 -1;10775 -1;09204 -1;09389 -1;11519 -1;11674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01510 B08256.159;04261 B08256.270;04389 B08256.167;06432 B08256.183;06837 B08256.169;06446 B08\
    256.184;06844 B08256.171;09204 B08256.185;09389 B08256.173;07641 B08256.271;07901 B08256.175;1\
    0448 B08256.187;10768 B08256.177;10455 B08256.188;10775 B08256.179;11519 B08256.189;11674 B082\
    56.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1140217) 67108864, degreeTerms% "01500 1;0\
    1501 -1;07120 -1;07317 -1;07641 -1;07901 -1;09829 -1;10086 -1;10448 -1;10768 -1;09836 -1;1\
    0093 -1;10455 -1;10775 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01501 B08256.159;07120 B08256.190;07317 B08256.174;07641 B08256.271;07901 B08256.175;09829 B08\
    256.191;10086 B08256.176;10448 B08256.187;10768 B08256.177;09836 B08256.192;10093 B08256.178;1\
    0455 B08256.188;10775 B08256.179;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B082\
    56.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (223867) 67108864, degreeTerms% "01500 1;01506 -\
    1;05284 -1;05720 -1;06432 -1;06837 -1;09829 -1;10086 -1;10448 -1;10768 -1;08405 -1;08501 -1;09\
    204 -1;09389 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01506 B08256.159;05284 B08256.195;05720 B08256.168;06432 B08256.183;06837 B08256.169;08405 B08\
    256.196;08501 B08256.172;09204 B08256.185;09389 B08256.173;09829 B08256.191;10086 B08256.176;1\
    0448 B08256.187;10768 B08256.177;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B082\
    56.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01500 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1681) 2097152, degreeTerms% "01500 1;01503 -1;0\
    5298 -1;05727 -1;06446 -1;06844 -1;09836 -1;10093 -1;10455 -1;10775 -1;08405 -1;08501 -1;0920\
    4 -1;09389 -1;11109 -1;11334 -1;11519 -1;11674 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01503 B08256.159;05298 B08256.266;05727 B08256.170;06446 B08256.184;06844 B08256.171;08405 B08\
    256.196;08501 B08256.172;09204 B08256.185;09389 B08256.173;09836 B08256.192;10093 B08256.178;1\
    0455 B08256.188;10775 B08256.179;11109 B08256.193;11334 B08256.180;11519 B08256.189;11674 B082\
    56.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-163941) 16777216, degreeTerms% "07116 1;07\
    122 -1;16795 -1;17468 -1;19425 -1;20069 -1;19907 -1;20241 -1;23550 -1;23733 -1;24521 -1;25\
    090 -1;26573 -1;28196 -1;27640 -1;28715 -1;32270 -1;32780 -1;24522 -1;25091 -1;26574 -1;28\
    197 -1;27641 -1;28716 -1;32271 -1;32781 -1;34689 -1;34755 -1;34876 -1;35175 -1;34974 -1;35\
    231 -1;35328 -1;35440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07122 B08256.197;16795 B08256.198;17468 B08256.199;19425 B08256.200;20069 B08256.201;19907 B08\
    256.202;20241 B08256.203;23550 B08256.204;23733 B08256.205;24521 B08256.206;25090 B08256.207;2\
    6573 B08256.208;28196 B08256.209;27640 B08256.210;28715 B08256.211;32270 B08256.212;32780 B082\
    56.213;24522 B08256.214;25091 B08256.215;26574 B08256.216;28197 B08256.217;27641 B08256.218;28\
    716 B08256.219;32271 B08256.220;32781 B08256.221;34689 B08256.222;34755 B08256.223;34876 B0825\
    6.224;35175 B08256.225;34974 B08256.226;35231 B08256.227;35328 B08256.228;35440 B08256.229"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (72625) 4194304, degreeTerms% "07116 1;0712\
    1 -1;17033 -1;17468 -1;19454 -1;20069 -1;20119 -1;20241 -1;23668 -1;23733 -1;24712 -1;2509\
    0 -1;26625 -1;28196 -1;28483 -1;28715 -1;32647 -1;32780 -1;24714 -1;25091 -1;26627 -1;2819\
    7 -1;28484 -1;28716 -1;32648 -1;32781 -1;34720 -1;34755 -1;35144 -1;35175 -1;35200 -1;3523\
    1 -1;35379 -1;35440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07121 B08256.197;17033 B08256.230;17468 B08256.199;19454 B08256.231;20069 B08256.201;20119 B08\
    256.272;20241 B08256.203;23668 B08256.273;23733 B08256.205;24712 B08256.234;25090 B08256.207;2\
    6625 B08256.235;28196 B08256.209;28483 B08256.236;28715 B08256.211;32647 B08256.237;32780 B082\
    56.213;24714 B08256.238;25091 B08256.215;26627 B08256.239;28197 B08256.217;28484 B08256.240;28\
    716 B08256.219;32648 B08256.241;32781 B08256.221;34720 B08256.242;34755 B08256.223;35144 B0825\
    6.243;35175 B08256.225;35200 B08256.244;35231 B08256.227;35379 B08256.245;35440 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (47573) 67108864, degreeTerms% "07116 1;0712\
    0 -1;17744 -1;19425 -1;19454 -1;20069 -1;23504 -1;23550 -1;23668 -1;23733 -1;22741 -1;2657\
    3 -1;26625 -1;28196 -1;32159 -1;32270 -1;32647 -1;32780 -1;22750 -1;26574 -1;26627 -1;2819\
    7 -1;32160 -1;32271 -1;32648 -1;32781 -1;30514 -1;34876 -1;35144 -1;35175 -1;35277 -1;3532\
    8 -1;35379 -1;35440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07120 B08256.197;17744 B08256.246;19425 B08256.200;19454 B08256.231;20069 B08256.201;23504 B08\
    256.247;23550 B08256.204;23668 B08256.273;23733 B08256.205;22741 B08256.248;26573 B08256.208;2\
    6625 B08256.235;28196 B08256.209;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B082\
    56.213;22750 B08256.250;26574 B08256.216;26627 B08256.239;28197 B08256.217;32160 B08256.251;32\
    271 B08256.220;32648 B08256.241;32781 B08256.221;30514 B08256.252;34876 B08256.224;35144 B0825\
    6.243;35175 B08256.225;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08416


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (274075) 33554432, degreeTerms% "07116 1;0711\
    9 -1;19394 -1;19907 -1;20119 -1;20241 -1;23504 -1;23550 -1;23668 -1;23733 -1;27516 -1;2764\
    0 -1;28483 -1;28715 -1;32159 -1;32270 -1;32647 -1;32780 -1;27517 -1;27641 -1;28484 -1;2871\
    6 -1;32160 -1;32271 -1;32648 -1;32781 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;3532\
    8 -1;35379 -1;35440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07119 B08256.197;19394 B08256.254;19907 B08256.202;20119 B08256.272;20241 B08256.203;23504 B08\
    256.247;23550 B08256.204;23668 B08256.273;23733 B08256.205;27516 B08256.255;27640 B08256.210;2\
    8483 B08256.236;28715 B08256.211;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B082\
    56.213;27517 B08256.256;27641 B08256.218;28484 B08256.240;28716 B08256.219;32160 B08256.251;32\
    271 B08256.220;32648 B08256.241;32781 B08256.221;34932 B08256.257;34974 B08256.226;35200 B0825\
    6.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (145569) 67108864, degreeTerms% "07116 1;0711\
    8 -1;21834 -1;24521 -1;24712 -1;25090 -1;22741 -1;26573 -1;26625 -1;28196 -1;27516 -1;2764\
    0 -1;28483 -1;28715 -1;32159 -1;32270 -1;32647 -1;32780 -1;28089 -1;34689 -1;34720 -1;3475\
    5 -1;30514 -1;34876 -1;35144 -1;35175 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;3532\
    8 -1;35379 -1;35440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07118 B08256.197;21834 B08256.259;24521 B08256.206;24712 B08256.234;25090 B08256.207;22741 B08\
    256.248;26573 B08256.208;26625 B08256.235;28196 B08256.209;27516 B08256.255;27640 B08256.210;2\
    8483 B08256.236;28715 B08256.211;32159 B08256.249;32270 B08256.212;32647 B08256.237;32780 B082\
    56.213;28089 B08256.260;34689 B08256.222;34720 B08256.242;34755 B08256.223;30514 B08256.252;34\
    876 B08256.224;35144 B08256.243;35175 B08256.225;34932 B08256.257;34974 B08256.226;35200 B0825\
    6.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07116 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-114449) 33554432, degreeTerms% "07116 1;07117 -\
    1;21854 -1;24522 -1;24714 -1;25091 -1;22750 -1;26574 -1;26627 -1;28197 -1;27517 -1;27641 -1;28\
    484 -1;28716 -1;32160 -1;32271 -1;32648 -1;32781 -1;28089 -1;34689 -1;34720 -1;34755 -1;30514 \
    -1;34876 -1;35144 -1;35175 -1;34932 -1;34974 -1;35200 -1;35231 -1;35277 -1;35328 -1;35379 -1;3\
    5440 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07117 B08256.197;21854 B08256.268;24522 B08256.214;24714 B08256.238;25091 B08256.215;22750 B08\
    256.250;26574 B08256.216;26627 B08256.239;28197 B08256.217;27517 B08256.256;27641 B08256.218;2\
    8484 B08256.240;28716 B08256.219;32160 B08256.251;32271 B08256.220;32648 B08256.241;32781 B082\
    56.221;28089 B08256.260;34689 B08256.222;34720 B08256.242;34755 B08256.223;30514 B08256.252;34\
    876 B08256.224;35144 B08256.243;35175 B08256.225;34932 B08256.257;34974 B08256.226;35200 B0825\
    6.244;35231 B08256.227;35277 B08256.253;35328 B08256.228;35379 B08256.245;35440 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (4889) 2097152, degreeTerms% "07123 1;07128 -1;16\
    796 -1;17469 -1;19418 -1;20071 -1;19908 -1;20243 -1;23552 -1;23736 -1;24524 -2;25092 -2;26562 \
    -2;28199 -2;27643 -2;28718 -2;32275 -2;32785 -2;34691 -1;34757 -1;34877 -1;35176 -1;34975 -1;3\
    5232 -1;35329 -1;35441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07128 B08256.197;16796 B08256.198;17469 B08256.199;19418 B08256.200;20071 B08256.201;19908 B08\
    256.202;20243 B08256.203;23552 B08256.204;23736 B08256.205;24524 B08256.206;25092 B08256.207;2\
    6562 B08256.208;28199 B08256.209;27643 B08256.210;28718 B08256.211;32275 B08256.212;32785 B082\
    56.213;24524 B08256.214;25092 B08256.215;26562 B08256.216;28199 B08256.217;27643 B08256.218;28\
    718 B08256.219;32275 B08256.220;32785 B08256.221;34691 B08256.222;34757 B08256.223;34877 B0825\
    6.224;35176 B08256.225;34975 B08256.226;35232 B08256.227;35329 B08256.228;35441 B08256.229"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-367479) 33554432, degreeTerms% "07123 1;07127 -\
    1;17037 -1;17469 -1;19449 -1;20071 -1;20120 -1;20243 -1;23670 -1;23736 -1;24718 -2;25092 -2;26\
    617 -2;28199 -2;28486 -2;28718 -2;32652 -2;32785 -2;34722 -1;34757 -1;35145 -1;35176 -1;35201 \
    -1;35232 -1;35380 -1;35441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07127 B08256.197;17037 B08256.230;17469 B08256.199;19449 B08256.231;20071 B08256.201;20120 B08\
    256.272;20243 B08256.203;23670 B08256.273;23736 B08256.205;24718 B08256.234;25092 B08256.207;2\
    6617 B08256.235;28199 B08256.209;28486 B08256.236;28718 B08256.211;32652 B08256.237;32785 B082\
    56.213;24718 B08256.238;25092 B08256.215;26617 B08256.239;28199 B08256.217;28486 B08256.240;28\
    718 B08256.219;32652 B08256.241;32785 B08256.221;34722 B08256.242;34757 B08256.223;35145 B0825\
    6.243;35176 B08256.225;35201 B08256.244;35232 B08256.227;35380 B08256.245;35441 B08256.229"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-827225) 67108864, degreeTerms% "07123 1;07126 -\
    1;17739 -1;19418 -1;19449 -1;20071 -1;23505 -1;23552 -1;23670 -1;23736 -1;22730 -2;26562 -2;26\
    617 -2;28199 -2;32164 -2;32275 -2;32652 -2;32785 -2;30502 -1;34877 -1;35145 -1;35176 -1;35278 \
    -1;35329 -1;35380 -1;35441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07126 B08256.197;17739 B08256.246;19418 B08256.200;19449 B08256.231;20071 B08256.201;23505 B08\
    256.247;23552 B08256.204;23670 B08256.273;23736 B08256.205;22730 B08256.248;26562 B08256.208;2\
    6617 B08256.235;28199 B08256.209;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B082\
    56.213;22730 B08256.250;26562 B08256.216;26617 B08256.239;28199 B08256.217;32164 B08256.251;32\
    275 B08256.220;32652 B08256.241;32785 B08256.221;30502 B08256.252;34877 B08256.224;35145 B0825\
    6.243;35176 B08256.225;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-563369) 33554432, degreeTerms% "07123 1;07125 -\
    1;19382 -1;19908 -1;20120 -1;20243 -1;23505 -1;23552 -1;23670 -1;23736 -1;27515 -2;27643 -2;28\
    486 -2;28718 -2;32164 -2;32275 -2;32652 -2;32785 -2;34933 -1;34975 -1;35201 -1;35232 -1;35278 \
    -1;35329 -1;35380 -1;35441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07125 B08256.197;19382 B08256.254;19908 B08256.202;20120 B08256.272;20243 B08256.203;23505 B08\
    256.247;23552 B08256.204;23670 B08256.273;23736 B08256.205;27515 B08256.255;27643 B08256.210;2\
    8486 B08256.236;28718 B08256.211;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B082\
    56.213;27515 B08256.256;27643 B08256.218;28486 B08256.240;28718 B08256.219;32164 B08256.251;32\
    275 B08256.220;32652 B08256.241;32785 B08256.221;34933 B08256.257;34975 B08256.226;35201 B0825\
    6.244;35232 B08256.227;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07123 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (503177) 67108864, degreeTerms% "07123 1;0712\
    4 -1;21849 -1;24524 -1;24718 -1;25092 -1;22730 -1;26562 -1;26617 -1;28199 -1;27515 -1;2764\
    3 -1;28486 -1;28718 -1;32164 -1;32275 -1;32652 -1;32785 -1;28099 -1;34691 -1;34722 -1;3475\
    7 -1;30502 -1;34877 -1;35145 -1;35176 -1;34933 -1;34975 -1;35201 -1;35232 -1;35278 -1;3532\
    9 -1;35380 -1;35441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07124 B08256.258;21849 B08256.259;24524 B08256.206;24718 B08256.234;25092 B08256.207;22730 B08\
    256.248;26562 B08256.208;26617 B08256.235;28199 B08256.209;27515 B08256.255;27643 B08256.210;2\
    8486 B08256.236;28718 B08256.211;32164 B08256.249;32275 B08256.212;32652 B08256.237;32785 B082\
    56.213;28099 B08256.260;34691 B08256.222;34722 B08256.242;34757 B08256.223;30502 B08256.252;34\
    877 B08256.224;35145 B08256.243;35176 B08256.225;34933 B08256.257;34975 B08256.226;35201 B0825\
    6.244;35232 B08256.227;35278 B08256.253;35329 B08256.228;35380 B08256.245;35441 B08256.229"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (503177) 67108864, degreeTerms% "07123 1;0712\
    4 -1;21849 -1;24524 -1;24718 -1;25092 -1;22730 -1;26562 -1;26617 -1;28199 -1;27515 -1;2764\
    3 -1;28486 -1;28718 -1;32164 -1;32275 -1;32652 -1;32785 -1;28099 -1;34691 -1;34722 -1;3475\
    7 -1;30502 -1;34877 -1;35145 -1;35176 -1;34933 -1;34975 -1;35201 -1;35232 -1;35278 -1;3532\
    9 -1;35380 -1;35441 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-17923) 8388608, degreeTerms% "01621 1;01632 -1;\
    04182 -1;04426 -1;07328 -1;07951 -1;05781 -2;06942 -2;10140 -2;10827 -2;08515 -1;09440 -1;1139\
    6 -1;11733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01632 B08256.159;04182 B08256.261;04426 B08256.167;05781 B08256.168;06942 B08256.169;05781 B08\
    256.170;06942 B08256.171;08515 B08256.265;09440 B08256.173;07328 B08256.262;07951 B08256.175;1\
    0140 B08256.176;10827 B08256.177;10140 B08256.178;10827 B08256.179;11396 B08256.180;11733 B082\
    56.181"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-918153) 67108864, degreeTerms% "01621 1;01628 \
    -1;04309 -1;04426 -1;07650 -1;07951 -1;06551 -2;06942 -2;10532 -2;10827 -2;09273 -1;09440 -1;1\
    1578 -1;11733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01628 B08256.159;04309 B08256.182;04426 B08256.167;06551 B08256.183;06942 B08256.169;06551 B08\
    256.184;06942 B08256.171;09273 B08256.185;09440 B08256.173;07650 B08256.186;07951 B08256.175;1\
    0532 B08256.187;10827 B08256.177;10532 B08256.188;10827 B08256.179;11578 B08256.189;11733 B082\
    56.181"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-389329) 16777216, degreeTerms% "01621 1;01622 \
    -1;07132 -1;07328 -1;07650 -1;07951 -1;09906 -2;10140 -2;10532 -2;10827 -2;11171 -1;11396 -1;1\
    1578 -1;11733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01622 B08256.159;07132 B08256.190;07328 B08256.262;07650 B08256.186;07951 B08256.175;09906 B08\
    256.191;10140 B08256.176;10532 B08256.187;10827 B08256.177;09906 B08256.192;10140 B08256.178;1\
    0532 B08256.188;10827 B08256.179;11171 B08256.193;11396 B08256.180;11578 B08256.189;11733 B082\
    56.181"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01621 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-951677) 67108864, degreeTerms% "01621 1;01624 \
    -1;05340 -1;05781 -1;06551 -1;06942 -1;09906 -1;10140 -1;10532 -1;10827 -1;08419 -1;08515 -1;0\
    9273 -1;09440 -1;11171 -1;11396 -1;11578 -1;11733 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01624 B08256.194;05340 B08256.195;05781 B08256.168;06551 B08256.183;06942 B08256.169;08419 B08\
    256.196;08515 B08256.265;09273 B08256.185;09440 B08256.173;09906 B08256.191;10140 B08256.176;1\
    0532 B08256.187;10827 B08256.177;11171 B08256.193;11396 B08256.180;11578 B08256.189;11733 B082\
    56.181"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-951677) 67108864, degreeTerms% "01621 1;01624 \
    -1;05340 -1;05781 -1;06551 -1;06942 -1;09906 -1;10140 -1;10532 -1;10827 -1;08419 -1;08515 -1;0\
    9273 -1;09440 -1;11171 -1;11396 -1;11578 -1;11733 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1751975) 33554432, degreeTerms% "07129 1;0\
    7134 -1;16797 -1;17470 -1;19404 -1;20072 -1;19909 -1;20251 -1;23553 -1;23745 -1;24525 -2;2\
    5094 -2;26542 -2;28201 -2;27662 -2;28739 -2;32286 -2;32797 -2;34692 -1;34758 -1;34878 -1;3\
    5177 -1;34976 -1;35233 -1;35330 -1;35442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07134 B08256.197;16797 B08256.198;17470 B08256.199;19404 B08256.200;20072 B08256.201;19909 B08\
    256.202;20251 B08256.203;23553 B08256.204;23745 B08256.205;24525 B08256.206;25094 B08256.207;2\
    6542 B08256.208;28201 B08256.209;27662 B08256.210;28739 B08256.211;32286 B08256.212;32797 B082\
    56.213;24525 B08256.214;25094 B08256.215;26542 B08256.216;28201 B08256.217;27662 B08256.218;28\
    739 B08256.219;32286 B08256.220;32797 B08256.221;34692 B08256.267;34758 B08256.223;34878 B0825\
    6.224;35177 B08256.225;34976 B08256.226;35233 B08256.227;35330 B08256.228;35442 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-428833) 67108864, degreeTerms% "07129 1;07133 \
    -1;17049 -1;17470 -1;19435 -1;20072 -1;20121 -1;20251 -1;23671 -1;23745 -1;24741 -2;25094 -2;2\
    6597 -2;28201 -2;28497 -2;28739 -2;32653 -2;32797 -2;34723 -1;34758 -1;35146 -1;35177 -1;3520\
    2 -1;35233 -1;35381 -1;35442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07133 B08256.197;17049 B08256.230;17470 B08256.199;19435 B08256.231;20072 B08256.201;20121 B08\
    256.232;20251 B08256.203;23671 B08256.233;23745 B08256.205;24741 B08256.234;25094 B08256.207;2\
    6597 B08256.235;28201 B08256.209;28497 B08256.236;28739 B08256.211;32653 B08256.237;32797 B082\
    56.213;24741 B08256.238;25094 B08256.215;26597 B08256.239;28201 B08256.217;28497 B08256.240;28\
    739 B08256.219;32653 B08256.241;32797 B08256.221;34723 B08256.242;34758 B08256.223;35146 B0825\
    6.243;35177 B08256.225;35202 B08256.244;35233 B08256.227;35381 B08256.245;35442 B08256.229"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08432


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (80903) 4194304, degreeTerms% "07129 1;07132 \
    -1;17732 -1;19404 -1;19435 -1;20072 -1;23507 -1;23553 -1;23671 -1;23745 -1;22709 -2;26542 \
    -2;26597 -2;28201 -2;32165 -2;32286 -2;32653 -2;32797 -2;30485 -1;34878 -1;35146 -1;35177 \
    -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07132 B08256.197;17732 B08256.246;19404 B08256.200;19435 B08256.231;20072 B08256.201;23507 B08\
    256.247;23553 B08256.204;23671 B08256.233;23745 B08256.205;22709 B08256.248;26542 B08256.208;2\
    6597 B08256.235;28201 B08256.209;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B082\
    56.213;22709 B08256.250;26542 B08256.216;26597 B08256.239;28201 B08256.217;32165 B08256.251;32\
    286 B08256.220;32653 B08256.241;32797 B08256.221;30485 B08256.252;34878 B08256.224;35146 B0825\
    6.243;35177 B08256.225;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (44963) 67108864, degreeTerms% "07129 1;0713\
    1 -1;19400 -1;19909 -1;20121 -1;20251 -1;23507 -1;23553 -1;23671 -1;23745 -1;27534 -2;2766\
    2 -2;28497 -2;28739 -2;32165 -2;32286 -2;32653 -2;32797 -2;34934 -1;34976 -1;35202 -1;3523\
    3 -1;35279 -1;35330 -1;35381 -1;35442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07131 B08256.197;19400 B08256.254;19909 B08256.202;20121 B08256.232;20251 B08256.203;23507 B08\
    256.247;23553 B08256.204;23671 B08256.233;23745 B08256.205;27534 B08256.255;27662 B08256.210;2\
    8497 B08256.236;28739 B08256.211;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B082\
    56.213;27534 B08256.256;27662 B08256.218;28497 B08256.240;28739 B08256.219;32165 B08256.251;32\
    286 B08256.220;32653 B08256.241;32797 B08256.221;34934 B08256.257;34976 B08256.226;35202 B0825\
    6.244;35233 B08256.227;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07129 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1831103) 67108864, degreeTerms% "07129 1;07\
    130 -1;21843 -1;24525 -1;24741 -1;25094 -1;22709 -1;26542 -1;26597 -1;28201 -1;27534 -1;27\
    662 -1;28497 -1;28739 -1;32165 -1;32286 -1;32653 -1;32797 -1;28095 -1;34692 -1;34723 -1;34\
    758 -1;30485 -1;34878 -1;35146 -1;35177 -1;34934 -1;34976 -1;35202 -1;35233 -1;35279 -1;35\
    330 -1;35381 -1;35442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07130 B08256.258;21843 B08256.259;24525 B08256.206;24741 B08256.234;25094 B08256.207;22709 B08\
    256.248;26542 B08256.208;26597 B08256.235;28201 B08256.209;27534 B08256.255;27662 B08256.210;2\
    8497 B08256.236;28739 B08256.211;32165 B08256.249;32286 B08256.212;32653 B08256.237;32797 B082\
    56.213;28095 B08256.260;34692 B08256.267;34723 B08256.242;34758 B08256.223;30485 B08256.252;34\
    878 B08256.224;35146 B08256.243;35177 B08256.225;34934 B08256.257;34976 B08256.226;35202 B0825\
    6.244;35233 B08256.227;35279 B08256.253;35330 B08256.228;35381 B08256.245;35442 B08256.229"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1831103) 67108864, degreeTerms% "07129 1;07\
    130 -1;21843 -1;24525 -1;24741 -1;25094 -1;22709 -1;26542 -1;26597 -1;28201 -1;27534 -1;27\
    662 -1;28497 -1;28739 -1;32165 -1;32286 -1;32653 -1;32797 -1;28095 -1;34692 -1;34723 -1;34\
    758 -1;30485 -1;34878 -1;35146 -1;35177 -1;34934 -1;34976 -1;35202 -1;35233 -1;35279 -1;35\
    330 -1;35381 -1;35442 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1717151) 67108864, degreeTerms% "01558 1;01573 -\
    1;04163 -1;04407 -1;07340 -1;07958 -1;05713 -1;06876 -1;10119 -1;10801 -1;05753 -1;06917 -1;10\
    146 -1;10833 -1;08495 -1;09414 -1;11354 -1;11694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01573 B08256.159;04163 B08256.261;04407 B08256.167;05713 B08256.274;06876 B08256.169;05753 B08\
    256.275;06917 B08256.171;08495 B08256.265;09414 B08256.173;07340 B08256.262;07958 B08256.175;1\
    0119 B08256.176;10801 B08256.177;10146 B08256.276;10833 B08256.277;11354 B08256.180;11694 B082\
    56.181"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1709121) 67108864, degreeTerms% "01558 1;01568 -\
    1;04286 -1;04407 -1;07657 -1;07958 -1;06474 -1;06876 -1;10483 -1;10801 -1;06516 -1;06917 -1;10\
    539 -1;10833 -1;09231 -1;09414 -1;11539 -1;11694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01568 B08256.159;04286 B08256.182;04407 B08256.167;06474 B08256.183;06876 B08256.169;06516 B08\
    256.184;06917 B08256.171;09231 B08256.185;09414 B08256.173;07657 B08256.186;07958 B08256.175;1\
    0483 B08256.187;10801 B08256.177;10539 B08256.188;10833 B08256.277;11539 B08256.189;11694 B082\
    56.181"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-70699) 67108864, degreeTerms% "01558 1;0155\
    9 -1;07139 -1;07340 -1;07657 -1;07958 -1;09864 -1;10119 -1;10483 -1;10801 -1;09913 -1;1014\
    6 -1;10539 -1;10833 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01559 B08256.159;07139 B08256.190;07340 B08256.262;07657 B08256.186;07958 B08256.175;09864 B08\
    256.191;10119 B08256.176;10483 B08256.187;10801 B08256.177;09913 B08256.192;10146 B08256.276;1\
    0539 B08256.188;10833 B08256.277;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B082\
    56.181"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-165095) 33554432, degreeTerms% "01558 1;01564 -\
    1;05235 -1;05713 -1;06474 -1;06876 -1;09864 -1;10119 -1;10483 -1;10801 -1;08358 -1;08495 -1;09\
    231 -1;09414 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01564 B08256.159;05235 B08256.195;05713 B08256.274;06474 B08256.183;06876 B08256.169;08358 B08\
    256.196;08495 B08256.265;09231 B08256.185;09414 B08256.173;09864 B08256.191;10119 B08256.176;1\
    0483 B08256.187;10801 B08256.177;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B082\
    56.181"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01558 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-158437) 67108864, degreeTerms% "01558 1;01561 -\
    1;05312 -1;05753 -1;06516 -1;06917 -1;09913 -1;10146 -1;10539 -1;10833 -1;08358 -1;08495 -1;09\
    231 -1;09414 -1;11129 -1;11354 -1;11539 -1;11694 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01561 B08256.159;05312 B08256.266;05753 B08256.275;06516 B08256.184;06917 B08256.171;08358 B08\
    256.196;08495 B08256.265;09231 B08256.185;09414 B08256.173;09913 B08256.192;10146 B08256.276;1\
    0539 B08256.188;10833 B08256.277;11129 B08256.193;11354 B08256.180;11539 B08256.189;11694 B082\
    56.181"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2284707) 33554432, degreeTerms% "07135 1;07\
    141 -1;16798 -1;17471 -1;19408 -1;20074 -1;19911 -1;20252 -1;23555 -1;23746 -1;24518 -1;25\
    095 -1;26546 -1;28203 -1;27655 -1;28731 -1;32287 -1;32798 -1;24526 -1;25096 -1;26548 -1;28\
    204 -1;27663 -1;28740 -1;32288 -1;32799 -1;34687 -1;34759 -1;34879 -1;35178 -1;34977 -1;35\
    234 -1;35331 -1;35443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07141 B08256.197;16798 B08256.198;17471 B08256.199;19408 B08256.200;20074 B08256.201;19911 B08\
    256.202;20252 B08256.203;23555 B08256.204;23746 B08256.205;24518 B08256.278;25095 B08256.207;2\
    6546 B08256.208;28203 B08256.209;27655 B08256.210;28731 B08256.211;32287 B08256.212;32798 B082\
    56.213;24526 B08256.279;25096 B08256.215;26548 B08256.216;28204 B08256.217;27663 B08256.218;28\
    740 B08256.219;32288 B08256.220;32799 B08256.221;34687 B08256.267;34759 B08256.223;34879 B0825\
    6.224;35178 B08256.225;34977 B08256.226;35234 B08256.227;35331 B08256.228;35443 B08256.229"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-384425) 67108864, degreeTerms% "07135 1;07\
    140 -1;17050 -1;17471 -1;19441 -1;20074 -1;20122 -1;20252 -1;23672 -1;23746 -1;24742 -1;25\
    095 -1;26604 -1;28203 -1;28489 -1;28731 -1;32654 -1;32798 -1;24743 -1;25096 -1;26605 -1;28\
    204 -1;28498 -1;28740 -1;32655 -1;32799 -1;34724 -1;34759 -1;35147 -1;35178 -1;35203 -1;35\
    234 -1;35382 -1;35443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07140 B08256.197;17050 B08256.230;17471 B08256.199;19441 B08256.231;20074 B08256.201;20122 B08\
    256.232;20252 B08256.203;23672 B08256.233;23746 B08256.205;24742 B08256.234;25095 B08256.207;2\
    6604 B08256.235;28203 B08256.209;28489 B08256.236;28731 B08256.211;32654 B08256.237;32798 B082\
    56.213;24743 B08256.238;25096 B08256.215;26605 B08256.239;28204 B08256.217;28498 B08256.240;28\
    740 B08256.219;32655 B08256.241;32799 B08256.221;34724 B08256.242;34759 B08256.223;35147 B0825\
    6.243;35178 B08256.225;35203 B08256.244;35234 B08256.227;35382 B08256.245;35443 B08256.229"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1452241) 67108864, degreeTerms% "07135 1;0\
    7139 -1;17735 -1;19408 -1;19441 -1;20074 -1;23508 -1;23555 -1;23672 -1;23746 -1;22712 -1;2\
    6546 -1;26604 -1;28203 -1;32166 -1;32287 -1;32654 -1;32798 -1;22716 -1;26548 -1;26605 -1;2\
    8204 -1;32167 -1;32288 -1;32655 -1;32799 -1;30488 -1;34879 -1;35147 -1;35178 -1;35280 -1;3\
    5331 -1;35382 -1;35443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07139 B08256.197;17735 B08256.246;19408 B08256.200;19441 B08256.231;20074 B08256.201;23508 B08\
    256.247;23555 B08256.204;23672 B08256.233;23746 B08256.205;22712 B08256.248;26546 B08256.208;2\
    6604 B08256.235;28203 B08256.209;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B082\
    56.213;22716 B08256.250;26548 B08256.216;26605 B08256.239;28204 B08256.217;32167 B08256.251;32\
    288 B08256.220;32655 B08256.241;32799 B08256.221;30488 B08256.252;34879 B08256.224;35147 B0825\
    6.243;35178 B08256.225;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-568857) 8388608, degreeTerms% "07135 1;07138 -\
    1;19397 -1;19911 -1;20122 -1;20252 -1;23508 -1;23555 -1;23672 -1;23746 -1;27521 -1;27655 -1;28\
    489 -1;28731 -1;32166 -1;32287 -1;32654 -1;32798 -1;27528 -1;27663 -1;28498 -1;28740 -1;32167 \
    -1;32288 -1;32655 -1;32799 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;35331 -1;35382 -1;3\
    5443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07138 B08256.197;19397 B08256.254;19911 B08256.202;20122 B08256.232;20252 B08256.203;23508 B08\
    256.247;23555 B08256.204;23672 B08256.233;23746 B08256.205;27521 B08256.255;27655 B08256.210;2\
    8489 B08256.236;28731 B08256.211;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B082\
    56.213;27528 B08256.256;27663 B08256.218;28498 B08256.240;28740 B08256.219;32167 B08256.251;32\
    288 B08256.220;32655 B08256.241;32799 B08256.221;34935 B08256.257;34977 B08256.226;35203 B0825\
    6.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1500579) 33554432, degreeTerms% "07135 1;0\
    7137 -1;21825 -1;24518 -1;24742 -1;25095 -1;22712 -1;26546 -1;26604 -1;28203 -1;27521 -1;2\
    7655 -1;28489 -1;28731 -1;32166 -1;32287 -1;32654 -1;32798 -1;28080 -1;34687 -1;34724 -1;3\
    4759 -1;30488 -1;34879 -1;35147 -1;35178 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;3\
    5331 -1;35382 -1;35443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07137 B08256.197;21825 B08256.259;24518 B08256.278;24742 B08256.234;25095 B08256.207;22712 B08\
    256.248;26546 B08256.208;26604 B08256.235;28203 B08256.209;27521 B08256.255;27655 B08256.210;2\
    8489 B08256.236;28731 B08256.211;32166 B08256.249;32287 B08256.212;32654 B08256.237;32798 B082\
    56.213;28080 B08256.260;34687 B08256.267;34724 B08256.242;34759 B08256.223;30488 B08256.252;34\
    879 B08256.224;35147 B08256.243;35178 B08256.225;34935 B08256.257;34977 B08256.226;35203 B0825\
    6.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨923, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07135 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-283155) 16777216, degreeTerms% "07135 1;07\
    136 -1;21846 -1;24526 -1;24743 -1;25096 -1;22716 -1;26548 -1;26605 -1;28204 -1;27528 -1;27\
    663 -1;28498 -1;28740 -1;32167 -1;32288 -1;32655 -1;32799 -1;28080 -1;34687 -1;34724 -1;34\
    759 -1;30488 -1;34879 -1;35147 -1;35178 -1;34935 -1;34977 -1;35203 -1;35234 -1;35280 -1;35\
    331 -1;35382 -1;35443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "07136 B08256.197;21846 B08256.268;24526 B08256.279;24743 B08256.238;25096 B08256.215;22716 B08\
    256.250;26548 B08256.216;26605 B08256.239;28204 B08256.217;27528 B08256.256;27663 B08256.218;2\
    8498 B08256.240;28740 B08256.219;32167 B08256.251;32288 B08256.220;32655 B08256.241;32799 B082\
    56.221;28080 B08256.260;34687 B08256.267;34724 B08256.242;34759 B08256.223;30488 B08256.252;34\
    879 B08256.224;35147 B08256.243;35178 B08256.225;34935 B08256.257;34977 B08256.226;35203 B0825\
    6.244;35234 B08256.227;35280 B08256.253;35331 B08256.228;35382 B08256.245;35443 B08256.229"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00923.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01637 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-708101) 67108864, degreeTerms% "01637 1;01652 \
    -1;04193 -1;04431 -1;07347 -1;07971 -1;05786 -1;06948 -1;10152 -1;10846 -1;05791 -1;06955 -1;1\
    0159 -1;10853 -1;08519 -1;09450 -1;11415 -1;11744 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01652 B08256.159;04193 B08256.261;04431 B08256.167;05786 B08256.168;06948 B08256.169;05791 B08\
    256.170;06955 B08256.171;08519 B08256.265;09450 B08256.173;07347 B08256.262;07971 B08256.175;1\
    0152 B08256.176;10846 B08256.177;10159 B08256.178;10853 B08256.179;11415 B08256.180;11744 B082\
    56.181"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08432
end
end
