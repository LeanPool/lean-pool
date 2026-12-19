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




public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows10368
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask00956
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
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0168 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03399 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-109181) 33554432, degreeTerms% "03399 1;03400 -\
    1;12117 -1;13838 -1;13270 -2;14918 -2;14571 -1;15318 -1;14047 -1;15463 -1;15034 -2;15585 -2;15\
    373 -1;15758 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03400 B10752.0;12117 B10752.1;13270 B10752.2;13270 B10752.3;14571 B10752.4;13838 B10752.5;1491\
    8 B10752.6;14918 B10752.7;15318 B10752.8;14047 B10752.9;15034 B10752.10;15034 B10752.11;15373 \
    B10752.12;15463 B10752.13;15585 B10752.14;15585 B10752.15;15758 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-168157) 8388608, degreeTerms% "08915 1;0892\
    0 -1;17824 -1;19661 -2;20996 -1;22852 -1;26906 -2;30828 -1;23077 -1;27119 -2;31096 -1;3066\
    9 -1;36910 -2;37980 -1;32562 -1;32790 -2;33890 -1;38192 -1;38761 -2;39809 -1;38405 -1;3904\
    6 -2;39862 -1;39978 -1;40156 -2;40315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08920 B10752.17;17824 B10752.18;19661 B10752.19;19661 B10752.20;20996 B10752.21;22852 B10752.2\
    2;26906 B10752.23;26906 B10752.24;30828 B10752.25;23077 B10752.26;27119 B10752.27;27119 B10752\
    .28;31096 B10752.29;30669 B10752.30;36910 B10752.31;36910 B10752.32;37980 B10752.33;32562 B107\
    52.34;32790 B10752.35;32790 B10752.36;33890 B10752.37;38192 B10752.38;38761 B10752.39;38761 B1\
    0752.40;39809 B10752.41;38405 B10752.42;39046 B10752.43;39046 B10752.44;39862 B10752.45;39978 \
    B10752.46;40156 B10752.47;40156 B10752.48;40315 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-957919) 67108864, degreeTerms% "08915 1;08919 -\
    1;18562 -1;19661 -1;20394 -1;20996 -1;26460 -1;26906 -1;28969 -1;30828 -1;26774 -1;27119 -1;30\
    940 -1;31096 -1;36818 -1;36910 -1;37925 -1;37980 -1;28724 -1;32790 -1;29954 -1;33890 -1;37143 \
    -1;38761 -1;37521 -1;39809 -1;38955 -1;39046 -1;39825 -1;39862 -1;40051 -1;40156 -1;40239 -1;4\
    0315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08919 B10752.50;18562 B10752.51;19661 B10752.19;20394 B10752.52;20996 B10752.21;26460 B10752.5\
    3;26906 B10752.23;28969 B10752.54;30828 B10752.25;26774 B10752.55;27119 B10752.27;30940 B10752\
    .56;31096 B10752.29;36818 B10752.57;36910 B10752.31;37925 B10752.58;37980 B10752.33;28724 B107\
    52.59;32790 B10752.35;29954 B10752.60;33890 B10752.37;37143 B10752.61;38761 B10752.39;37521 B1\
    0752.62;39809 B10752.41;38955 B10752.63;39046 B10752.43;39825 B10752.64;39862 B10752.45;40051 \
    B10752.65;40156 B10752.47;40239 B10752.66;40315 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-957919) 67108864, degreeTerms% "08915 1;08919 -\
    1;18562 -1;19661 -1;20394 -1;20996 -1;26460 -1;26906 -1;28969 -1;30828 -1;26774 -1;27119 -1;30\
    940 -1;31096 -1;36818 -1;36910 -1;37925 -1;37980 -1;28724 -1;32790 -1;29954 -1;33890 -1;37143 \
    -1;38761 -1;37521 -1;39809 -1;38955 -1;39046 -1;39825 -1;39862 -1;40051 -1;40156 -1;40239 -1;4\
    0315 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-464547) 67108864, degreeTerms% "08915 1;08918 -\
    1;22506 -1;22852 -1;26460 -2;26906 -2;28969 -1;30828 -1;30333 -1;30669 -1;36818 -2;36910 -2;37\
    925 -1;37980 -1;37018 -1;38192 -1;37143 -2;38761 -2;37521 -1;39809 -1;39917 -1;39978 -1;40051 \
    -2;40156 -2;40239 -1;40315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08918 B10752.17;22506 B10752.67;22852 B10752.22;26460 B10752.53;26906 B10752.23;26460 B10752.6\
    8;26906 B10752.24;28969 B10752.54;30828 B10752.25;30333 B10752.69;30669 B10752.30;36818 B10752\
    .57;36910 B10752.31;36818 B10752.70;36910 B10752.32;37925 B10752.58;37980 B10752.33;37018 B107\
    52.71;38192 B10752.38;37143 B10752.61;38761 B10752.39;37143 B10752.72;38761 B10752.40;37521 B1\
    0752.62;39809 B10752.41;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 \
    B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (165219) 8388608, degreeTerms% "08915 1;0891\
    7 -1;22579 -1;23077 -1;26774 -2;27119 -2;30940 -1;31096 -1;30333 -1;30669 -1;36818 -2;3691\
    0 -2;37925 -1;37980 -1;38354 -1;38405 -1;38955 -2;39046 -2;39825 -1;39862 -1;39917 -1;3997\
    8 -1;40051 -2;40156 -2;40239 -1;40315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08917 B10752.17;22579 B10752.75;23077 B10752.26;26774 B10752.55;27119 B10752.27;26774 B10752.7\
    6;27119 B10752.28;30940 B10752.56;31096 B10752.29;30333 B10752.69;30669 B10752.30;36818 B10752\
    .57;36910 B10752.31;36818 B10752.70;36910 B10752.32;37925 B10752.58;37980 B10752.33;38354 B107\
    52.77;38405 B10752.42;38955 B10752.63;39046 B10752.43;38955 B10752.78;39046 B10752.44;39825 B1\
    0752.64;39862 B10752.45;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 \
    B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08915 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2380061) 67108864, degreeTerms% "08915 1;08916 \
    -1;28111 -1;32562 -1;28724 -2;32790 -2;29954 -1;33890 -1;37018 -1;38192 -1;37143 -2;38761 -2;3\
    7521 -1;39809 -1;38354 -1;38405 -1;38955 -2;39046 -2;39825 -1;39862 -1;39917 -1;39978 -1;4005\
    1 -2;40156 -2;40239 -1;40315 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08916 B10752.17;28111 B10752.79;32562 B10752.34;28724 B10752.59;32790 B10752.35;28724 B10752.8\
    0;32790 B10752.36;29954 B10752.60;33890 B10752.37;37018 B10752.71;38192 B10752.38;37143 B10752\
    .61;38761 B10752.39;37143 B10752.72;38761 B10752.40;37521 B10752.62;39809 B10752.41;38354 B107\
    52.77;38405 B10752.42;38955 B10752.63;39046 B10752.43;38955 B10752.78;39046 B10752.44;39825 B1\
    0752.64;39862 B10752.45;39917 B10752.73;39978 B10752.46;40051 B10752.65;40156 B10752.47;40051 \
    B10752.74;40156 B10752.48;40239 B10752.66;40315 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-600301) 33554432, degreeTerms% "03449 1;03452 -\
    1;08927 -1;10771 -1;10882 -1;11677 -1;13400 -1;14154 -1;14265 -1;14457 -1;13845 -1;14932 -1;15\
    062 -1;15349 -1;15433 -1;15606 -1;15673 -1;15776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03452 B10752.0;08927 B10752.81;10771 B10752.82;10882 B10752.83;11677 B10752.84;13400 B107\
      52.85;14154 B10752.86;14265 B10752.87;14457 B10752.88;13845 B10752.5;14932 B10752.6;1506\
      2 B10752.7;15349 B10752.8;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B10752.1\
      6"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-329489) 16777216, degreeTerms% "03449 1;03461 -\
    1;06907 -1;10771 -1;08194 -1;11677 -1;10814 -1;14154 -1;11721 -1;14457 -1;13284 -1;14932 -1;14\
    584 -1;15349 -1;15034 -1;15606 -1;15397 -1;15776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03461 B10752.0;06907 B10752.89;08194 B10752.90;10771 B10752.82;11677 B10752.84;10814 B107\
      52.91;11721 B10752.92;14154 B10752.86;14457 B10752.88;13284 B10752.2;14584 B10752.4;1493\
      2 B10752.6;15349 B10752.8;15034 B10752.93;15397 B10752.12;15606 B10752.14;15776 B10752.1\
      6"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-540543) 67108864, degreeTerms% "03449 1;03456 -\
    1;06990 -1;10882 -1;08194 -1;11677 -1;10907 -1;14265 -1;11721 -1;14457 -1;13379 -1;15062 -1;14\
    584 -1;15349 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03456 B10752.0;06990 B10752.94;08194 B10752.90;10882 B10752.83;11677 B10752.84;10907 B107\
      52.95;11721 B10752.92;14265 B10752.87;14457 B10752.88;13379 B10752.3;14584 B10752.4;1506\
      2 B10752.7;15349 B10752.8;15110 B10752.11;15397 B10752.12;15673 B10752.15;15776 B10752.1\
      6"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-342353) 67108864, degreeTerms% "03449 1;03451 \
    -1;08991 -1;13400 -1;10814 -1;14154 -1;10907 -1;14265 -1;11721 -1;14457 -1;13928 -1;15433 -1;1\
    5034 -1;15606 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03451 B10752.0;08991 B10752.96;10814 B10752.91;10907 B10752.95;11721 B10752.92;13400 B107\
      52.85;14154 B10752.86;14265 B10752.87;14457 B10752.88;13928 B10752.9;15034 B10752.93;151\
      10 B10752.11;15397 B10752.12;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B1075\
      2.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03449 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-222619) 16777216, degreeTerms% "03449 1;03450 \
    -1;12128 -1;13845 -1;13284 -1;14932 -1;13379 -1;15062 -1;14584 -1;15349 -1;13928 -1;15433 -1;1\
    5034 -1;15606 -1;15110 -1;15673 -1;15397 -1;15776 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03450 B10752.0;12128 B10752.1;13284 B10752.2;13379 B10752.3;14584 B10752.4;13845 B10752.5;1493\
    2 B10752.6;15062 B10752.7;15349 B10752.8;13928 B10752.9;15034 B10752.93;15110 B10752.11;15397 \
    B10752.12;15433 B10752.13;15606 B10752.14;15673 B10752.15;15776 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (40891) 8388608, degreeTerms% "08921 1;0892\
    7 -1;17825 -1;19662 -1;19672 -1;20997 -1;22844 -1;26907 -1;26918 -1;30829 -1;23078 -1;2712\
    1 -1;27132 -1;31098 -1;30660 -1;36911 -1;36920 -1;37981 -1;32566 -1;32795 -1;32829 -1;3389\
    6 -1;38193 -1;38762 -1;38767 -1;39810 -1;38406 -1;39047 -1;39058 -1;39863 -1;39979 -1;4015\
    7 -1;40165 -1;40316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08927 B10752.17;17825 B10752.18;19662 B10752.19;19672 B10752.20;20997 B10752.21;22844 B10752.2\
    2;26907 B10752.23;26918 B10752.24;30829 B10752.25;23078 B10752.26;27121 B10752.27;27132 B10752\
    .28;31098 B10752.29;30660 B10752.30;36911 B10752.31;36920 B10752.32;37981 B10752.33;32566 B107\
    52.34;32795 B10752.35;32829 B10752.36;33896 B10752.37;38193 B10752.38;38762 B10752.39;38767 B1\
    0752.40;39810 B10752.41;38406 B10752.42;39047 B10752.43;39058 B10752.44;39863 B10752.45;39979 \
    B10752.46;40157 B10752.47;40165 B10752.48;40316 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1153495) 67108864, degreeTerms% "08921 1;0\
    8926 -1;18563 -1;19662 -1;20397 -1;20997 -1;26460 -1;26907 -1;28973 -1;30829 -1;26775 -1;2\
    7121 -1;30941 -1;31098 -1;36818 -1;36911 -1;37926 -1;37981 -1;28729 -1;32795 -1;29959 -1;3\
    3896 -1;37146 -1;38762 -1;37525 -1;39810 -1;38956 -1;39047 -1;39826 -1;39863 -1;40052 -1;4\
    0157 -1;40240 -1;40316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08926 B10752.17;18563 B10752.51;19662 B10752.19;20397 B10752.52;20997 B10752.21;26460 B10752.9\
    7;26907 B10752.23;28973 B10752.54;30829 B10752.25;26775 B10752.55;27121 B10752.27;30941 B10752\
    .56;31098 B10752.29;36818 B10752.98;36911 B10752.31;37926 B10752.58;37981 B10752.33;28729 B107\
    52.59;32795 B10752.35;29959 B10752.60;33896 B10752.37;37146 B10752.61;38762 B10752.39;37525 B1\
    0752.62;39810 B10752.41;38956 B10752.63;39047 B10752.43;39826 B10752.64;39863 B10752.45;40052 \
    B10752.65;40157 B10752.47;40240 B10752.66;40316 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-679883) 33554432, degreeTerms% "08921 1;08\
    925 -1;18598 -1;19672 -1;20397 -1;20997 -1;26467 -1;26918 -1;28973 -1;30829 -1;26785 -1;27\
    132 -1;30941 -1;31098 -1;36826 -1;36920 -1;37926 -1;37981 -1;28759 -1;32829 -1;29959 -1;33\
    896 -1;37180 -1;38767 -1;37525 -1;39810 -1;38967 -1;39058 -1;39826 -1;39863 -1;40060 -1;40\
    165 -1;40240 -1;40316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08925 B10752.17;18598 B10752.99;19672 B10752.20;20397 B10752.52;20997 B10752.21;26467 B10752.6\
    8;26918 B10752.24;28973 B10752.54;30829 B10752.25;26785 B10752.76;27132 B10752.28;30941 B10752\
    .56;31098 B10752.29;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;28759 B107\
    52.80;32829 B10752.36;29959 B10752.60;33896 B10752.37;37180 B10752.72;38767 B10752.40;37525 B1\
    0752.62;39810 B10752.41;38967 B10752.78;39058 B10752.44;39826 B10752.64;39863 B10752.45;40060 \
    B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (134375) 33554432, degreeTerms% "08921 1;08924 -\
    1;22501 -1;22844 -1;26460 -1;26907 -1;26467 -1;26918 -1;28973 -1;30829 -1;30325 -1;30660 -1;36\
    818 -1;36911 -1;36826 -1;36920 -1;37926 -1;37981 -1;37021 -1;38193 -1;37146 -1;38762 -1;37180 \
    -1;38767 -1;37525 -1;39810 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40165 -1;40240 -1;4\
    0316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08924 B10752.17;22501 B10752.67;22844 B10752.22;26460 B10752.97;26907 B10752.23;26467 B10752.6\
    8;26918 B10752.24;28973 B10752.54;30829 B10752.25;30325 B10752.69;30660 B10752.30;36818 B10752\
    .98;36911 B10752.31;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;37021 B107\
    52.71;38193 B10752.38;37146 B10752.61;38762 B10752.39;37180 B10752.72;38767 B10752.40;37525 B1\
    0752.62;39810 B10752.41;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 \
    B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1231435) 67108864, degreeTerms% "08921 1;08\
    923 -1;22580 -1;23078 -1;26775 -1;27121 -1;26785 -1;27132 -1;30941 -1;31098 -1;30325 -1;30\
    660 -1;36818 -1;36911 -1;36826 -1;36920 -1;37926 -1;37981 -1;38355 -1;38406 -1;38956 -1;39\
    047 -1;38967 -1;39058 -1;39826 -1;39863 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40\
    165 -1;40240 -1;40316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08923 B10752.17;22580 B10752.75;23078 B10752.26;26775 B10752.55;27121 B10752.27;26785 B10752.7\
    6;27132 B10752.28;30941 B10752.56;31098 B10752.29;30325 B10752.69;30660 B10752.30;36818 B10752\
    .98;36911 B10752.31;36826 B10752.70;36920 B10752.32;37926 B10752.58;37981 B10752.33;38355 B107\
    52.77;38406 B10752.42;38956 B10752.63;39047 B10752.43;38967 B10752.78;39058 B10752.44;39826 B1\
    0752.64;39863 B10752.45;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 \
    B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08921 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-346447) 16777216, degreeTerms% "08921 1;08922 -\
    1;28116 -1;32566 -1;28729 -1;32795 -1;28759 -1;32829 -1;29959 -1;33896 -1;37021 -1;38193 -1;37\
    146 -1;38762 -1;37180 -1;38767 -1;37525 -1;39810 -1;38355 -1;38406 -1;38956 -1;39047 -1;38967 \
    -1;39058 -1;39826 -1;39863 -1;39918 -1;39979 -1;40052 -1;40157 -1;40060 -1;40165 -1;40240 -1;4\
    0316 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08922 B10752.17;28116 B10752.79;32566 B10752.34;28729 B10752.59;32795 B10752.35;28759 B10752.8\
    0;32829 B10752.36;29959 B10752.60;33896 B10752.37;37021 B10752.71;38193 B10752.38;37146 B10752\
    .61;38762 B10752.39;37180 B10752.72;38767 B10752.40;37525 B10752.62;39810 B10752.41;38355 B107\
    52.77;38406 B10752.42;38956 B10752.63;39047 B10752.43;38967 B10752.78;39058 B10752.44;39826 B1\
    0752.64;39863 B10752.45;39918 B10752.73;39979 B10752.46;40052 B10752.65;40157 B10752.47;40060 \
    B10752.74;40165 B10752.48;40240 B10752.66;40316 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-422019) 67108864, degreeTerms% "08928 1;08934 -\
    1;17826 -1;19664 -1;19674 -1;20998 -1;22854 -1;26909 -1;26920 -1;30830 -1;23080 -1;27122 -1;27\
    133 -1;31099 -1;30671 -1;36912 -1;36921 -1;37982 -1;32565 -1;32794 -1;32828 -1;33895 -1;38194 \
    -1;38763 -1;38768 -1;39811 -1;38407 -1;39048 -1;39059 -1;39864 -1;39980 -1;40158 -1;40166 -1;4\
    0317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08934 B10752.17;17826 B10752.18;19664 B10752.19;19674 B10752.20;20998 B10752.21;22854 B10752.2\
    2;26909 B10752.23;26920 B10752.24;30830 B10752.25;23080 B10752.26;27122 B10752.27;27133 B10752\
    .28;31099 B10752.29;30671 B10752.30;36912 B10752.31;36921 B10752.32;37982 B10752.33;32565 B107\
    52.34;32794 B10752.35;32828 B10752.36;33895 B10752.37;38194 B10752.38;38763 B10752.39;38768 B1\
    0752.40;39811 B10752.41;38407 B10752.42;39048 B10752.43;39059 B10752.44;39864 B10752.45;39980 \
    B10752.46;40158 B10752.47;40166 B10752.48;40317 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-894305) 67108864, degreeTerms% "08928 1;08933 -\
    1;18564 -1;19664 -1;20398 -1;20998 -1;26461 -1;26909 -1;28974 -1;30830 -1;26776 -1;27122 -1;30\
    942 -1;31099 -1;36819 -1;36912 -1;37927 -1;37982 -1;28727 -1;32794 -1;29958 -1;33895 -1;37147 \
    -1;38763 -1;37526 -1;39811 -1;38957 -1;39048 -1;39827 -1;39864 -1;40053 -1;40158 -1;40241 -1;4\
    0317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08933 B10752.17;18564 B10752.51;19664 B10752.19;20398 B10752.52;20998 B10752.21;26461 B10752.5\
    3;26909 B10752.23;28974 B10752.54;30830 B10752.25;26776 B10752.55;27122 B10752.27;30942 B10752\
    .56;31099 B10752.29;36819 B10752.57;36912 B10752.31;37927 B10752.58;37982 B10752.33;28727 B107\
    52.59;32794 B10752.35;29958 B10752.60;33895 B10752.37;37147 B10752.61;38763 B10752.39;37526 B1\
    0752.62;39811 B10752.41;38957 B10752.63;39048 B10752.43;39827 B10752.64;39864 B10752.45;40053 \
    B10752.65;40158 B10752.47;40241 B10752.66;40317 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-109985) 33554432, degreeTerms% "08928 1;08932 -\
    1;18599 -1;19674 -1;20398 -1;20998 -1;26468 -1;26920 -1;28974 -1;30830 -1;26786 -1;27133 -1;30\
    942 -1;31099 -1;36827 -1;36921 -1;37927 -1;37982 -1;28757 -1;32828 -1;29958 -1;33895 -1;37181 \
    -1;38768 -1;37526 -1;39811 -1;38968 -1;39059 -1;39827 -1;39864 -1;40061 -1;40166 -1;40241 -1;4\
    0317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08932 B10752.17;18599 B10752.99;19674 B10752.20;20398 B10752.52;20998 B10752.21;26468 B10752.6\
    8;26920 B10752.24;28974 B10752.54;30830 B10752.25;26786 B10752.76;27133 B10752.28;30942 B10752\
    .56;31099 B10752.29;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;28757 B107\
    52.80;32828 B10752.36;29958 B10752.60;33895 B10752.37;37181 B10752.72;38768 B10752.40;37526 B1\
    0752.62;39811 B10752.41;38968 B10752.78;39059 B10752.44;39827 B10752.64;39864 B10752.45;40061 \
    B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (223809) 67108864, degreeTerms% "08928 1;0893\
    1 -1;22507 -1;22854 -1;26461 -1;26909 -1;26468 -1;26920 -1;28974 -1;30830 -1;30334 -1;3067\
    1 -1;36819 -1;36912 -1;36827 -1;36921 -1;37927 -1;37982 -1;37022 -1;38194 -1;37147 -1;3876\
    3 -1;37181 -1;38768 -1;37526 -1;39811 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;4016\
    6 -1;40241 -1;40317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08931 B10752.17;22507 B10752.67;22854 B10752.22;26461 B10752.53;26909 B10752.23;26468 B10752.6\
    8;26920 B10752.24;28974 B10752.54;30830 B10752.25;30334 B10752.69;30671 B10752.30;36819 B10752\
    .57;36912 B10752.31;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;37022 B107\
    52.71;38194 B10752.38;37147 B10752.61;38763 B10752.39;37181 B10752.72;38768 B10752.40;37526 B1\
    0752.62;39811 B10752.41;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 \
    B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-234417) 16777216, degreeTerms% "08928 1;08930 -\
    1;22581 -1;23080 -1;26776 -1;27122 -1;26786 -1;27133 -1;30942 -1;31099 -1;30334 -1;30671 -1;36\
    819 -1;36912 -1;36827 -1;36921 -1;37927 -1;37982 -1;38356 -1;38407 -1;38957 -1;39048 -1;38968 \
    -1;39059 -1;39827 -1;39864 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;40166 -1;40241 -1;4\
    0317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08930 B10752.17;22581 B10752.75;23080 B10752.26;26776 B10752.55;27122 B10752.27;26786 B10752.7\
    6;27133 B10752.28;30942 B10752.56;31099 B10752.29;30334 B10752.69;30671 B10752.30;36819 B10752\
    .57;36912 B10752.31;36827 B10752.70;36921 B10752.32;37927 B10752.58;37982 B10752.33;38356 B107\
    52.77;38407 B10752.42;38957 B10752.63;39048 B10752.43;38968 B10752.78;39059 B10752.44;39827 B1\
    0752.64;39864 B10752.45;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 \
    B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08928 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (201177) 67108864, degreeTerms% "08928 1;0892\
    9 -1;28114 -1;32565 -1;28727 -1;32794 -1;28757 -1;32828 -1;29958 -1;33895 -1;37022 -1;3819\
    4 -1;37147 -1;38763 -1;37181 -1;38768 -1;37526 -1;39811 -1;38356 -1;38407 -1;38957 -1;3904\
    8 -1;38968 -1;39059 -1;39827 -1;39864 -1;39919 -1;39980 -1;40053 -1;40158 -1;40061 -1;4016\
    6 -1;40241 -1;40317 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08929 B10752.17;28114 B10752.79;32565 B10752.34;28727 B10752.59;32794 B10752.35;28757 B10752.8\
    0;32828 B10752.36;29958 B10752.60;33895 B10752.37;37022 B10752.71;38194 B10752.38;37147 B10752\
    .61;38763 B10752.39;37181 B10752.72;38768 B10752.40;37526 B10752.62;39811 B10752.41;38356 B107\
    52.77;38407 B10752.42;38957 B10752.63;39048 B10752.43;38968 B10752.78;39059 B10752.44;39827 B1\
    0752.64;39864 B10752.45;39919 B10752.73;39980 B10752.46;40053 B10752.65;40158 B10752.47;40061 \
    B10752.74;40166 B10752.48;40241 B10752.66;40317 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-18009) 2097152, degreeTerms% "03292 1;03295 -1;\
    08941 -1;10736 -1;10763 -1;11614 -1;13398 -1;14061 -1;14080 -1;14406 -1;13880 -1;14890 -1;1491\
    7 -1;15268 -1;15430 -1;15523 -1;15536 -1;15712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03295 B10752.0;08941 B10752.81;10736 B10752.100;10763 B10752.101;11614 B10752.84;13398 B10752.\
    102;14061 B10752.86;14080 B10752.87;14406 B10752.88;13880 B10752.5;14890 B10752.103;14917 B107\
    52.104;15268 B10752.8;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-488815) 33554432, degreeTerms% "03292 1;03304 -\
    1;06821 -1;10736 -1;08144 -1;11614 -1;10741 -1;14061 -1;11620 -1;14406 -1;13198 -1;14890 -1;14\
    545 -1;15268 -1;14907 -1;15523 -1;15273 -1;15712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03304 B10752.0;06821 B10752.89;08144 B10752.90;10736 B10752.100;11614 B10752.84;10741 B10752.1\
    06;11620 B10752.92;14061 B10752.86;14406 B10752.88;13198 B10752.2;14545 B10752.4;14890 B10752.\
    103;15268 B10752.8;14907 B10752.10;15273 B10752.12;15523 B10752.14;15712 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-806097) 67108864, degreeTerms% "03292 1;03299 \
    -1;06840 -1;10763 -1;08144 -1;11614 -1;10769 -1;14080 -1;11620 -1;14406 -1;13223 -1;14917 -1;1\
    4545 -1;15268 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03299 B10752.0;06840 B10752.94;08144 B10752.90;10763 B10752.101;11614 B10752.84;10769 B10752.9\
    5;11620 B10752.92;14080 B10752.87;14406 B10752.88;13223 B10752.3;14545 B10752.4;14917 B10752.1\
    04;15268 B10752.8;14928 B10752.11;15273 B10752.12;15536 B10752.15;15712 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-503299) 33554432, degreeTerms% "03292 1;03294 \
    -1;09037 -1;13398 -1;10741 -1;14061 -1;10769 -1;14080 -1;11620 -1;14406 -1;14033 -1;15430 -1;1\
    4907 -1;15523 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03294 B10752.0;09037 B10752.96;10741 B10752.106;10769 B10752.95;11620 B10752.92;13398 B10752.1\
    02;14061 B10752.86;14080 B10752.87;14406 B10752.88;14033 B10752.9;14907 B10752.10;14928 B10752\
    .11;15273 B10752.12;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03292 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-407559) 67108864, degreeTerms% "03292 1;03293 \
    -1;12092 -1;13880 -1;13198 -1;14890 -1;13223 -1;14917 -1;14545 -1;15268 -1;14033 -1;15430 -1;1\
    4907 -1;15523 -1;14928 -1;15536 -1;15273 -1;15712 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03293 B10752.0;12092 B10752.1;13198 B10752.2;13223 B10752.3;14545 B10752.4;13880 B10752.5;1489\
    0 B10752.103;14917 B10752.104;15268 B10752.8;14033 B10752.9;14907 B10752.10;14928 B10752.11;15\
    273 B10752.12;15430 B10752.105;15523 B10752.14;15536 B10752.15;15712 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (264265) 67108864, degreeTerms% "08935 1;08941 -\
    1;17827 -1;19665 -1;19675 -1;20999 -1;22858 -1;26910 -1;26921 -1;30831 -1;23084 -1;27123 -1;27\
    134 -1;31100 -1;30678 -1;36913 -1;36922 -1;37983 -1;32553 -1;32775 -1;32779 -1;33878 -1;38197 \
    -1;38748 -1;38752 -1;39802 -1;38410 -1;39052 -1;39063 -1;39869 -1;39981 -1;40159 -1;40167 -1;4\
    0318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08941 B10752.17;17827 B10752.18;19665 B10752.19;19675 B10752.20;20999 B10752.21;22858 B10752.2\
    2;26910 B10752.23;26921 B10752.24;30831 B10752.25;23084 B10752.26;27123 B10752.27;27134 B10752\
    .28;31100 B10752.29;30678 B10752.30;36913 B10752.31;36922 B10752.32;37983 B10752.33;32553 B107\
    52.34;32775 B10752.35;32779 B10752.36;33878 B10752.37;38197 B10752.38;38748 B10752.107;38752 B\
    10752.108;39802 B10752.109;38410 B10752.42;39052 B10752.43;39063 B10752.44;39869 B10752.45;399\
    81 B10752.46;40159 B10752.47;40167 B10752.48;40318 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3529) 2097152, degreeTerms% "08935 1;0894\
    0 -1;18558 -1;19665 -1;20386 -1;20999 -1;26462 -1;26910 -1;28958 -1;30831 -1;26778 -1;2712\
    3 -1;30943 -1;31100 -1;36820 -1;36913 -1;37928 -1;37983 -1;28710 -1;32775 -1;29943 -1;3387\
    8 -1;37128 -1;38748 -1;37512 -1;39802 -1;38961 -1;39052 -1;39832 -1;39869 -1;40054 -1;4015\
    9 -1;40242 -1;40318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08940 B10752.17;18558 B10752.51;19665 B10752.19;20386 B10752.52;20999 B10752.21;26462 B10752.5\
    3;26910 B10752.23;28958 B10752.54;30831 B10752.25;26778 B10752.55;27123 B10752.27;30943 B10752\
    .56;31100 B10752.29;36820 B10752.57;36913 B10752.31;37928 B10752.58;37983 B10752.33;28710 B107\
    52.59;32775 B10752.35;29943 B10752.60;33878 B10752.37;37128 B10752.61;38748 B10752.107;37512 B\
    10752.62;39802 B10752.109;38961 B10752.63;39052 B10752.43;39832 B10752.64;39869 B10752.45;4005\
    4 B10752.65;40159 B10752.47;40242 B10752.66;40318 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-13265) 16777216, degreeTerms% "08935 1;08939 -\
    1;18571 -1;19675 -1;20386 -1;20999 -1;26469 -1;26921 -1;28958 -1;30831 -1;26788 -1;27134 -1;30\
    943 -1;31100 -1;36828 -1;36922 -1;37928 -1;37983 -1;28714 -1;32779 -1;29943 -1;33878 -1;37132 \
    -1;38752 -1;37512 -1;39802 -1;38972 -1;39063 -1;39832 -1;39869 -1;40062 -1;40167 -1;40242 -1;4\
    0318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08939 B10752.17;18571 B10752.99;19675 B10752.20;20386 B10752.52;20999 B10752.21;26469 B10752.6\
    8;26921 B10752.24;28958 B10752.54;30831 B10752.25;26788 B10752.76;27134 B10752.28;30943 B10752\
    .56;31100 B10752.29;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;28714 B107\
    52.80;32779 B10752.36;29943 B10752.60;33878 B10752.37;37132 B10752.72;38752 B10752.108;37512 B\
    10752.62;39802 B10752.109;38972 B10752.78;39063 B10752.44;39832 B10752.64;39869 B10752.45;4006\
    2 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-21535) 2097152, degreeTerms% "08935 1;0893\
    8 -1;22511 -1;22858 -1;26462 -1;26910 -1;26469 -1;26921 -1;28958 -1;30831 -1;30341 -1;3067\
    8 -1;36820 -1;36913 -1;36828 -1;36922 -1;37928 -1;37983 -1;37010 -1;38197 -1;37128 -1;3874\
    8 -1;37132 -1;38752 -1;37512 -1;39802 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;4016\
    7 -1;40242 -1;40318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08938 B10752.17;22511 B10752.67;22858 B10752.22;26462 B10752.53;26910 B10752.23;26469 B10752.6\
    8;26921 B10752.24;28958 B10752.54;30831 B10752.25;30341 B10752.69;30678 B10752.30;36820 B10752\
    .57;36913 B10752.31;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;37010 B107\
    52.71;38197 B10752.38;37128 B10752.61;38748 B10752.107;37132 B10752.72;38752 B10752.108;37512 \
    B10752.62;39802 B10752.109;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;400\
    62 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (8833) 33554432, degreeTerms% "08935 1;08937 \
    -1;22585 -1;23084 -1;26778 -1;27123 -1;26788 -1;27134 -1;30943 -1;31100 -1;30341 -1;30678 \
    -1;36820 -1;36913 -1;36828 -1;36922 -1;37928 -1;37983 -1;38359 -1;38410 -1;38961 -1;39052 \
    -1;38972 -1;39063 -1;39832 -1;39869 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;40167 \
    -1;40242 -1;40318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08937 B10752.17;22585 B10752.75;23084 B10752.26;26778 B10752.55;27123 B10752.27;26788 B10752.7\
    6;27134 B10752.28;30943 B10752.56;31100 B10752.29;30341 B10752.69;30678 B10752.30;36820 B10752\
    .57;36913 B10752.31;36828 B10752.70;36922 B10752.32;37928 B10752.58;37983 B10752.33;38359 B107\
    52.77;38410 B10752.42;38961 B10752.63;39052 B10752.43;38972 B10752.78;39063 B10752.44;39832 B1\
    0752.64;39869 B10752.45;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;40062 \
    B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08935 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-656837) 33554432, degreeTerms% "08935 1;08936 -\
    1;28102 -1;32553 -1;28710 -1;32775 -1;28714 -1;32779 -1;29943 -1;33878 -1;37010 -1;38197 -1;37\
    128 -1;38748 -1;37132 -1;38752 -1;37512 -1;39802 -1;38359 -1;38410 -1;38961 -1;39052 -1;38972 \
    -1;39063 -1;39832 -1;39869 -1;39920 -1;39981 -1;40054 -1;40159 -1;40062 -1;40167 -1;40242 -1;4\
    0318 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08936 B10752.17;28102 B10752.79;32553 B10752.34;28710 B10752.59;32775 B10752.35;28714 B10752.8\
    0;32779 B10752.36;29943 B10752.60;33878 B10752.37;37010 B10752.71;38197 B10752.38;37128 B10752\
    .61;38748 B10752.107;37132 B10752.72;38752 B10752.108;37512 B10752.62;39802 B10752.109;38359 B\
    10752.77;38410 B10752.42;38961 B10752.63;39052 B10752.43;38972 B10752.78;39063 B10752.44;3983\
    2 B10752.64;39869 B10752.45;39920 B10752.73;39981 B10752.46;40054 B10752.65;40159 B10752.47;40\
    062 B10752.74;40167 B10752.48;40242 B10752.66;40318 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (78851) 33554432, degreeTerms% "03359 1;03361 -1;\
    08948 -1;10743 -1;10881 -1;11646 -1;13423 -1;14112 -1;14251 -1;14428 -1;13887 -1;14911 -1;1506\
    1 -1;15311 -1;15460 -1;15573 -1;15641 -1;15746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03361 B10752.0;08948 B10752.96;10743 B10752.91;10881 B10752.95;11646 B10752.92;13423 B10752.10\
    2;14112 B10752.86;14251 B10752.87;14428 B10752.88;13887 B10752.9;14911 B10752.93;15061 B10752.\
    11;15311 B10752.110;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-48973) 33554432, degreeTerms% "03359 1;0336\
    9 -1;06865 -1;10743 -1;08165 -1;11646 -1;10741 -1;14112 -1;11645 -1;14428 -1;13242 -1;1491\
    1 -1;14564 -1;15311 -1;14907 -1;15573 -1;15308 -1;15746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03369 B10752.0;06865 B10752.89;08165 B10752.90;10741 B10752.82;11645 B10752.84;10743 B107\
      52.91;11646 B10752.92;14112 B10752.86;14428 B10752.88;13242 B10752.2;14564 B10752.4;1490\
      7 B10752.6;15308 B10752.8;14911 B10752.93;15311 B10752.110;15573 B10752.14;15746 B10752.\
      16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (72185) 67108864, degreeTerms% "03359 1;03365 -1;\
    06976 -1;10881 -1;08165 -1;11646 -1;10880 -1;14251 -1;11645 -1;14428 -1;13372 -1;15061 -1;1456\
    4 -1;15311 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03365 B10752.0;06976 B10752.94;08165 B10752.90;10880 B10752.101;11645 B10752.84;10881 B10752.9\
    5;11646 B10752.92;14251 B10752.87;14428 B10752.88;13372 B10752.3;14564 B10752.4;15058 B10752.1\
    04;15308 B10752.8;15061 B10752.11;15311 B10752.110;15641 B10752.15;15746 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-148735) 67108864, degreeTerms% "03359 1;03362 -\
    1;08945 -1;13423 -1;10741 -1;14112 -1;10880 -1;14251 -1;11645 -1;14428 -1;13883 -1;15460 -1;14\
    907 -1;15573 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03362 B10752.0;08945 B10752.81;10741 B10752.82;10880 B10752.101;11645 B10752.84;13423 B10752.1\
    02;14112 B10752.86;14251 B10752.87;14428 B10752.88;13883 B10752.5;14907 B10752.6;15058 B10752.\
    104;15308 B10752.8;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03359 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-98579) 16777216, degreeTerms% "03359 1;0336\
    0 -1;12110 -1;13887 -1;13242 -1;14911 -1;13372 -1;15061 -1;14564 -1;15311 -1;13883 -1;1546\
    0 -1;14907 -1;15573 -1;15058 -1;15641 -1;15308 -1;15746 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03360 B10752.0;12110 B10752.1;13242 B10752.2;13372 B10752.3;14564 B10752.4;13883 B10752.5;1490\
    7 B10752.6;15058 B10752.104;15308 B10752.8;13887 B10752.9;14911 B10752.93;15061 B10752.11;1531\
    1 B10752.110;15460 B10752.105;15573 B10752.14;15641 B10752.15;15746 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3119) 16777216, degreeTerms% "08942 1;08948 \
    -1;17828 -1;19666 -1;19679 -1;21000 -1;22855 -1;26911 -1;26925 -1;30832 -1;23085 -1;27126 \
    -1;27139 -1;31103 -1;30672 -1;36914 -1;36926 -1;37984 -1;32560 -1;32788 -1;32825 -1;33888 \
    -1;38198 -1;38762 -1;38774 -1;39810 -1;38412 -1;39054 -1;39067 -1;39871 -1;39982 -1;40160 \
    -1;40170 -1;40319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08948 B10752.17;17828 B10752.18;19666 B10752.19;19679 B10752.20;21000 B10752.21;22855 B10752.2\
    2;26911 B10752.23;26925 B10752.24;30832 B10752.25;23085 B10752.26;27126 B10752.27;27139 B10752\
    .28;31103 B10752.29;30672 B10752.30;36914 B10752.31;36926 B10752.32;37984 B10752.33;32560 B107\
    52.34;32788 B10752.35;32825 B10752.36;33888 B10752.37;38198 B10752.38;38762 B10752.107;38774 B\
    10752.40;39810 B10752.109;38412 B10752.42;39054 B10752.43;39067 B10752.44;39871 B10752.45;3998\
    2 B10752.46;40160 B10752.47;40170 B10752.48;40319 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-164725) 33554432, degreeTerms% "08942 1;08947 -\
    1;18559 -1;19666 -1;20392 -1;21000 -1;26462 -1;26911 -1;28966 -1;30832 -1;26779 -1;27126 -1;30\
    945 -1;31103 -1;36820 -1;36914 -1;37930 -1;37984 -1;28721 -1;32788 -1;29952 -1;33888 -1;37141 \
    -1;38762 -1;37519 -1;39810 -1;38963 -1;39054 -1;39834 -1;39871 -1;40055 -1;40160 -1;40243 -1;4\
    0319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08947 B10752.17;18559 B10752.51;19666 B10752.19;20392 B10752.52;21000 B10752.21;26462 B10752.9\
    7;26911 B10752.23;28966 B10752.54;30832 B10752.25;26779 B10752.55;27126 B10752.27;30945 B10752\
    .56;31103 B10752.29;36820 B10752.98;36914 B10752.31;37930 B10752.58;37984 B10752.33;28721 B107\
    52.59;32788 B10752.35;29952 B10752.60;33888 B10752.37;37141 B10752.61;38762 B10752.107;37519 B\
    10752.62;39810 B10752.109;38963 B10752.63;39054 B10752.43;39834 B10752.64;39871 B10752.45;4005\
    5 B10752.65;40160 B10752.47;40243 B10752.66;40319 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-478563) 67108864, degreeTerms% "08942 1;08\
    946 -1;18600 -1;19679 -1;20392 -1;21000 -1;26473 -1;26925 -1;28966 -1;30832 -1;26793 -1;27\
    139 -1;30945 -1;31103 -1;36832 -1;36926 -1;37930 -1;37984 -1;28755 -1;32825 -1;29952 -1;33\
    888 -1;37178 -1;38774 -1;37519 -1;39810 -1;38976 -1;39067 -1;39834 -1;39871 -1;40065 -1;40\
    170 -1;40243 -1;40319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08946 B10752.17;18600 B10752.99;19679 B10752.20;20392 B10752.52;21000 B10752.21;26473 B10752.6\
    8;26925 B10752.24;28966 B10752.54;30832 B10752.25;26793 B10752.76;27139 B10752.28;30945 B10752\
    .56;31103 B10752.29;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;28755 B107\
    52.80;32825 B10752.36;29952 B10752.60;33888 B10752.37;37178 B10752.72;38774 B10752.40;37519 B1\
    0752.62;39810 B10752.109;38976 B10752.78;39067 B10752.44;39834 B10752.64;39871 B10752.45;4006\
    5 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (110921) 67108864, degreeTerms% "08942 1;08945 -\
    1;22508 -1;22855 -1;26462 -1;26911 -1;26473 -1;26925 -1;28966 -1;30832 -1;30335 -1;30672 -1;36\
    820 -1;36914 -1;36832 -1;36926 -1;37930 -1;37984 -1;37016 -1;38198 -1;37141 -1;38762 -1;37178 \
    -1;38774 -1;37519 -1;39810 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;40170 -1;40243 -1;4\
    0319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08945 B10752.17;22508 B10752.67;22855 B10752.22;26462 B10752.97;26911 B10752.23;26473 B10752.6\
    8;26925 B10752.24;28966 B10752.54;30832 B10752.25;30335 B10752.69;30672 B10752.30;36820 B10752\
    .98;36914 B10752.31;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;37016 B107\
    52.71;38198 B10752.38;37141 B10752.61;38762 B10752.107;37178 B10752.72;38774 B10752.40;37519 B\
    10752.62;39810 B10752.109;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;4006\
    5 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-45895) 2097152, degreeTerms% "08942 1;0894\
    4 -1;22586 -1;23085 -1;26779 -1;27126 -1;26793 -1;27139 -1;30945 -1;31103 -1;30335 -1;3067\
    2 -1;36820 -1;36914 -1;36832 -1;36926 -1;37930 -1;37984 -1;38361 -1;38412 -1;38963 -1;3905\
    4 -1;38976 -1;39067 -1;39834 -1;39871 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;4017\
    0 -1;40243 -1;40319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08944 B10752.17;22586 B10752.75;23085 B10752.26;26779 B10752.55;27126 B10752.27;26793 B10752.7\
    6;27139 B10752.28;30945 B10752.56;31103 B10752.29;30335 B10752.69;30672 B10752.30;36820 B10752\
    .98;36914 B10752.31;36832 B10752.70;36926 B10752.32;37930 B10752.58;37984 B10752.33;38361 B107\
    52.77;38412 B10752.42;38963 B10752.63;39054 B10752.43;38976 B10752.78;39067 B10752.44;39834 B1\
    0752.64;39871 B10752.45;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;40065 \
    B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08942 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (38427) 67108864, degreeTerms% "08942 1;0894\
    3 -1;28109 -1;32560 -1;28721 -1;32788 -1;28755 -1;32825 -1;29952 -1;33888 -1;37016 -1;3819\
    8 -1;37141 -1;38762 -1;37178 -1;38774 -1;37519 -1;39810 -1;38361 -1;38412 -1;38963 -1;3905\
    4 -1;38976 -1;39067 -1;39834 -1;39871 -1;39921 -1;39982 -1;40055 -1;40160 -1;40065 -1;4017\
    0 -1;40243 -1;40319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08943 B10752.17;28109 B10752.79;32560 B10752.34;28721 B10752.59;32788 B10752.35;28755 B10752.8\
    0;32825 B10752.36;29952 B10752.60;33888 B10752.37;37016 B10752.71;38198 B10752.38;37141 B10752\
    .61;38762 B10752.107;37178 B10752.72;38774 B10752.40;37519 B10752.62;39810 B10752.109;38361 B1\
    0752.77;38412 B10752.42;38963 B10752.63;39054 B10752.43;38976 B10752.78;39067 B10752.44;39834 \
    B10752.64;39871 B10752.45;39921 B10752.73;39982 B10752.46;40055 B10752.65;40160 B10752.47;4006\
    5 B10752.74;40170 B10752.48;40243 B10752.66;40319 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-291895) 33554432, degreeTerms% "03378 1;03381 \
    -1;08955 -1;10750 -1;10888 -1;11652 -1;13430 -1;14126 -1;14258 -1;14434 -1;13859 -1;14897 -1;1\
    5054 -1;15304 -1;15467 -1;15579 -1;15648 -1;15752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03381 B10752.0;08955 B10752.81;10750 B10752.82;10888 B10752.101;11652 B10752.84;13430 B10752.1\
    02;14126 B10752.86;14258 B10752.87;14434 B10752.88;13859 B10752.5;14897 B10752.6;15054 B10752.\
    104;15304 B10752.8;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-208021) 67108864, degreeTerms% "03378 1;03390 \
    -1;06872 -1;10750 -1;08172 -1;11652 -1;10802 -1;14126 -1;11696 -1;14434 -1;13154 -1;14897 -1;1\
    4560 -1;15304 -1;14968 -1;15579 -1;15367 -1;15752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03390 B10752.0;06872 B10752.89;08172 B10752.90;10750 B10752.82;11652 B10752.84;10802 B107\
      52.91;11696 B10752.92;14126 B10752.86;14434 B10752.88;13154 B10752.2;14560 B10752.111;14\
      897 B10752.6;15304 B10752.8;14968 B10752.93;15367 B10752.110;15579 B10752.14;15752 B1075\
      2.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-28295) 67108864, degreeTerms% "03378 1;0338\
    5 -1;06983 -1;10888 -1;08172 -1;11652 -1;10901 -1;14258 -1;11696 -1;14434 -1;13334 -1;1505\
    4 -1;14560 -1;15304 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03385 B10752.0;06983 B10752.94;08172 B10752.90;10888 B10752.101;11652 B10752.84;10901 B10752.9\
    5;11696 B10752.92;14258 B10752.87;14434 B10752.88;13334 B10752.3;14560 B10752.111;15054 B10752\
    .104;15304 B10752.8;15077 B10752.11;15367 B10752.110;15648 B10752.15;15752 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-268915) 67108864, degreeTerms% "03378 1;03380 -\
    1;09058 -1;13430 -1;10802 -1;14126 -1;10901 -1;14258 -1;11696 -1;14434 -1;13994 -1;15467 -1;14\
    968 -1;15579 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03380 B10752.0;09058 B10752.96;10802 B10752.91;10901 B10752.95;11696 B10752.92;13430 B10752.10\
    2;14126 B10752.86;14258 B10752.87;14434 B10752.88;13994 B10752.9;14968 B10752.93;15077 B10752.\
    11;15367 B10752.110;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03378 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-220553) 33554432, degreeTerms% "03378 1;03379 -\
    1;12045 -1;13859 -1;13154 -1;14897 -1;13334 -1;15054 -1;14560 -1;15304 -1;13994 -1;15467 -1;14\
    968 -1;15579 -1;15077 -1;15648 -1;15367 -1;15752 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03379 B10752.0;12045 B10752.1;13154 B10752.2;13334 B10752.3;14560 B10752.111;13859 B10752.5;14\
    897 B10752.6;15054 B10752.104;15304 B10752.8;13994 B10752.9;14968 B10752.93;15077 B10752.11;15\
    367 B10752.110;15467 B10752.105;15579 B10752.14;15648 B10752.15;15752 B10752.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (62251) 16777216, degreeTerms% "08949 1;0895\
    5 -1;17829 -1;19667 -1;19680 -1;21001 -1;22859 -1;26913 -1;26926 -1;30833 -1;23081 -1;2712\
    4 -1;27138 -1;31102 -1;30675 -1;36915 -1;36927 -1;37985 -1;32561 -1;32789 -1;32826 -1;3388\
    9 -1;38199 -1;38763 -1;38775 -1;39811 -1;38411 -1;39053 -1;39066 -1;39870 -1;39983 -1;4016\
    1 -1;40171 -1;40320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08955 B10752.17;17829 B10752.18;19667 B10752.19;19680 B10752.20;21001 B10752.21;22859 B10752.2\
    2;26913 B10752.23;26926 B10752.24;30833 B10752.25;23081 B10752.26;27124 B10752.27;27138 B10752\
    .28;31102 B10752.29;30675 B10752.30;36915 B10752.31;36927 B10752.32;37985 B10752.33;32561 B107\
    52.34;32789 B10752.35;32826 B10752.36;33889 B10752.37;38199 B10752.38;38763 B10752.107;38775 B\
    10752.40;39811 B10752.109;38411 B10752.42;39053 B10752.43;39066 B10752.44;39870 B10752.45;3998\
    3 B10752.46;40161 B10752.47;40171 B10752.48;40320 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-647183) 67108864, degreeTerms% "08949 1;08954 -\
    1;18560 -1;19667 -1;20393 -1;21001 -1;26463 -1;26913 -1;28968 -1;30833 -1;26777 -1;27124 -1;30\
    944 -1;31102 -1;36821 -1;36915 -1;37931 -1;37985 -1;28723 -1;32789 -1;29953 -1;33889 -1;37142 \
    -1;38763 -1;37520 -1;39811 -1;38962 -1;39053 -1;39833 -1;39870 -1;40056 -1;40161 -1;40244 -1;4\
    0320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08954 B10752.17;18560 B10752.51;19667 B10752.19;20393 B10752.52;21001 B10752.21;26463 B10752.9\
    7;26913 B10752.23;28968 B10752.54;30833 B10752.25;26777 B10752.55;27124 B10752.27;30944 B10752\
    .56;31102 B10752.29;36821 B10752.98;36915 B10752.31;37931 B10752.58;37985 B10752.33;28723 B107\
    52.59;32789 B10752.35;29953 B10752.60;33889 B10752.37;37142 B10752.61;38763 B10752.107;37520 B\
    10752.62;39811 B10752.109;38962 B10752.63;39053 B10752.43;39833 B10752.64;39870 B10752.45;4005\
    6 B10752.65;40161 B10752.47;40244 B10752.66;40320 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-437121) 67108864, degreeTerms% "08949 1;08953 -\
    1;18601 -1;19680 -1;20393 -1;21001 -1;26474 -1;26926 -1;28968 -1;30833 -1;26791 -1;27138 -1;30\
    944 -1;31102 -1;36833 -1;36927 -1;37931 -1;37985 -1;28756 -1;32826 -1;29953 -1;33889 -1;37179 \
    -1;38775 -1;37520 -1;39811 -1;38975 -1;39066 -1;39833 -1;39870 -1;40066 -1;40171 -1;40244 -1;4\
    0320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08953 B10752.17;18601 B10752.99;19680 B10752.20;20393 B10752.52;21001 B10752.21;26474 B10752.6\
    8;26926 B10752.24;28968 B10752.54;30833 B10752.25;26791 B10752.76;27138 B10752.28;30944 B10752\
    .56;31102 B10752.29;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;28756 B107\
    52.80;32826 B10752.36;29953 B10752.60;33889 B10752.37;37179 B10752.72;38775 B10752.40;37520 B1\
    0752.62;39811 B10752.109;38975 B10752.78;39066 B10752.44;39833 B10752.64;39870 B10752.45;4006\
    6 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (248233) 67108864, degreeTerms% "08949 1;0895\
    2 -1;22512 -1;22859 -1;26463 -1;26913 -1;26474 -1;26926 -1;28968 -1;30833 -1;30338 -1;3067\
    5 -1;36821 -1;36915 -1;36833 -1;36927 -1;37931 -1;37985 -1;37017 -1;38199 -1;37142 -1;3876\
    3 -1;37179 -1;38775 -1;37520 -1;39811 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;4017\
    1 -1;40244 -1;40320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08952 B10752.17;22512 B10752.67;22859 B10752.22;26463 B10752.97;26913 B10752.23;26474 B10752.6\
    8;26926 B10752.24;28968 B10752.54;30833 B10752.25;30338 B10752.69;30675 B10752.30;36821 B10752\
    .98;36915 B10752.31;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;37017 B107\
    52.71;38199 B10752.38;37142 B10752.61;38763 B10752.107;37179 B10752.72;38775 B10752.40;37520 B\
    10752.62;39811 B10752.109;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;4006\
    6 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (163585) 67108864, degreeTerms% "08949 1;0895\
    1 -1;22582 -1;23081 -1;26777 -1;27124 -1;26791 -1;27138 -1;30944 -1;31102 -1;30338 -1;3067\
    5 -1;36821 -1;36915 -1;36833 -1;36927 -1;37931 -1;37985 -1;38360 -1;38411 -1;38962 -1;3905\
    3 -1;38975 -1;39066 -1;39833 -1;39870 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;4017\
    1 -1;40244 -1;40320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08951 B10752.17;22582 B10752.75;23081 B10752.26;26777 B10752.55;27124 B10752.27;26791 B10752.7\
    6;27138 B10752.28;30944 B10752.56;31102 B10752.29;30338 B10752.69;30675 B10752.30;36821 B10752\
    .98;36915 B10752.31;36833 B10752.70;36927 B10752.32;37931 B10752.58;37985 B10752.33;38360 B107\
    52.77;38411 B10752.42;38962 B10752.63;39053 B10752.43;38975 B10752.78;39066 B10752.44;39833 B1\
    0752.64;39870 B10752.45;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;40066 \
    B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08949 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-52737) 8388608, degreeTerms% "08949 1;0895\
    0 -1;28110 -1;32561 -1;28723 -1;32789 -1;28756 -1;32826 -1;29953 -1;33889 -1;37017 -1;3819\
    9 -1;37142 -1;38763 -1;37179 -1;38775 -1;37520 -1;39811 -1;38360 -1;38411 -1;38962 -1;3905\
    3 -1;38975 -1;39066 -1;39833 -1;39870 -1;39922 -1;39983 -1;40056 -1;40161 -1;40066 -1;4017\
    1 -1;40244 -1;40320 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08950 B10752.17;28110 B10752.79;32561 B10752.34;28723 B10752.59;32789 B10752.35;28756 B10752.8\
    0;32826 B10752.36;29953 B10752.60;33889 B10752.37;37017 B10752.71;38199 B10752.38;37142 B10752\
    .61;38763 B10752.107;37179 B10752.72;38775 B10752.40;37520 B10752.62;39811 B10752.109;38360 B1\
    0752.77;38411 B10752.42;38962 B10752.63;39053 B10752.43;38975 B10752.78;39066 B10752.44;39833 \
    B10752.64;39870 B10752.45;39922 B10752.73;39983 B10752.46;40056 B10752.65;40161 B10752.47;4006\
    6 B10752.74;40171 B10752.48;40244 B10752.66;40320 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1351153) 33554432, degreeTerms% "03412 1;03414 \
    -1;08962 -1;10785 -1;10809 -1;11664 -1;13435 -1;14140 -1;14139 -1;14445 -1;13894 -1;14946 -1;1\
    5024 -1;15335 -1;15473 -1;15592 -1;15591 -1;15763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03414 B10752.0;08962 B10752.112;10809 B10752.106;10785 B10752.113;11664 B10752.114;13435 B1075\
    2.102;14139 B10752.86;14140 B10752.115;14445 B10752.88;13894 B10752.116;15024 B10752.10;14946 \
    B10752.117;15335 B10752.118;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4038711) 67108864, degreeTerms% "03412 1;0\
    3418 -1;06893 -1;10785 -1;08182 -1;11664 -1;10808 -1;14140 -1;11663 -1;14445 -1;13277 -1;1\
    4946 -1;14578 -1;15335 -1;15022 -1;15592 -1;15332 -1;15763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03418 B10752.0;06893 B10752.120;08182 B10752.90;10808 B10752.101;11663 B10752.84;10785 B10752.\
    113;11664 B10752.114;14140 B10752.115;14445 B10752.88;13277 B10752.121;14578 B10752.4;15022 B1\
    0752.104;15332 B10752.8;14946 B10752.117;15335 B10752.118;15592 B10752.119;15763 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1307689) 67108864, degreeTerms% "03412 1;0\
    3419 -1;06892 -1;10809 -1;08182 -1;11664 -1;10783 -1;14139 -1;11663 -1;14445 -1;13276 -1;1\
    5024 -1;14578 -1;15335 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03419 B10752.122;06892 B10752.89;08182 B10752.90;10783 B10752.82;11663 B10752.84;10809 B10752.\
    106;11664 B10752.114;14139 B10752.86;14445 B10752.88;13276 B10752.2;14578 B10752.4;14942 B1075\
    2.6;15332 B10752.8;15024 B10752.10;15335 B10752.118;15591 B10752.14;15763 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-689171) 67108864, degreeTerms% "03412 1;03415 \
    -1;08959 -1;13435 -1;10808 -1;14140 -1;10783 -1;14139 -1;11663 -1;14445 -1;13890 -1;15473 -1;1\
    5022 -1;15592 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03415 B10752.0;08959 B10752.81;10783 B10752.82;10808 B10752.101;11663 B10752.84;13435 B10752.1\
    02;14139 B10752.86;14140 B10752.115;14445 B10752.88;13890 B10752.5;14942 B10752.6;15022 B10752\
    .104;15332 B10752.8;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03412 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1089675) 67108864, degreeTerms% "03412 1;0\
    3413 -1;12122 -1;13894 -1;13277 -1;14946 -1;13276 -1;15024 -1;14578 -1;15335 -1;13890 -1;1\
    5473 -1;15022 -1;15592 -1;14942 -1;15591 -1;15332 -1;15763 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03413 B10752.0;12122 B10752.1;13276 B10752.2;13277 B10752.121;14578 B10752.4;13890 B10752\
      .5;14942 B10752.6;15022 B10752.104;15332 B10752.8;13894 B10752.116;15024 B10752.10;1494\
      6 B10752.117;15335 B10752.118;15473 B10752.105;15591 B10752.14;15592 B10752.119;15763 B1\
      0752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-724193) 33554432, degreeTerms% "08956 1;08\
    962 -1;17830 -1;19669 -1;19676 -1;21002 -1;22856 -1;26914 -1;26922 -1;30834 -1;23086 -1;27\
    128 -1;27137 -1;31106 -1;30673 -1;36916 -1;36924 -1;37987 -1;32563 -1;32791 -1;32809 -1;33\
    892 -1;38200 -1;38764 -1;38772 -1;39813 -1;38414 -1;39056 -1;39065 -1;39873 -1;39984 -1;40\
    162 -1;40168 -1;40321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08962 B10752.17;17830 B10752.18;19669 B10752.19;19676 B10752.20;21002 B10752.21;22856 B10752.2\
    2;26914 B10752.23;26922 B10752.24;30834 B10752.25;23086 B10752.26;27128 B10752.27;27137 B10752\
    .28;31106 B10752.29;30673 B10752.30;36916 B10752.31;36924 B10752.32;37987 B10752.33;32563 B107\
    52.34;32791 B10752.35;32809 B10752.36;33892 B10752.37;38200 B10752.38;38764 B10752.107;38772 B\
    10752.40;39813 B10752.109;38414 B10752.42;39056 B10752.43;39065 B10752.44;39873 B10752.45;3998\
    4 B10752.46;40162 B10752.47;40168 B10752.48;40321 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1014877) 67108864, degreeTerms% "08956 1;0\
    8961 -1;18565 -1;19669 -1;20395 -1;21002 -1;26464 -1;26914 -1;28970 -1;30834 -1;26783 -1;2\
    7128 -1;30947 -1;31106 -1;36822 -1;36916 -1;37933 -1;37987 -1;28725 -1;32791 -1;29956 -1;3\
    3892 -1;37144 -1;38764 -1;37523 -1;39813 -1;38965 -1;39056 -1;39836 -1;39873 -1;40057 -1;4\
    0162 -1;40245 -1;40321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08961 B10752.17;18565 B10752.51;19669 B10752.19;20395 B10752.52;21002 B10752.21;26464 B10752.5\
    3;26914 B10752.23;28970 B10752.54;30834 B10752.25;26783 B10752.55;27128 B10752.27;30947 B10752\
    .56;31106 B10752.29;36822 B10752.57;36916 B10752.31;37933 B10752.58;37987 B10752.33;28725 B107\
    52.59;32791 B10752.35;29956 B10752.60;33892 B10752.37;37144 B10752.61;38764 B10752.107;37523 B\
    10752.62;39813 B10752.109;38965 B10752.63;39056 B10752.43;39836 B10752.64;39873 B10752.45;4005\
    7 B10752.65;40162 B10752.47;40245 B10752.66;40321 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10800
end
end

/- ENReplay.Batches.Degree.B0169 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-24585) 2097152, degreeTerms% "08956 1;0896\
    0 -1;18579 -1;19676 -1;20395 -1;21002 -1;26470 -1;26922 -1;28970 -1;30834 -1;26789 -1;2713\
    7 -1;30947 -1;31106 -1;36830 -1;36924 -1;37933 -1;37987 -1;28733 -1;32809 -1;29956 -1;3389\
    2 -1;37162 -1;38772 -1;37523 -1;39813 -1;38974 -1;39065 -1;39836 -1;39873 -1;40063 -1;4016\
    8 -1;40245 -1;40321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08960 B10752.17;18579 B10752.99;19676 B10752.20;20395 B10752.52;21002 B10752.21;26470 B10752.6\
    8;26922 B10752.24;28970 B10752.54;30834 B10752.25;26789 B10752.76;27137 B10752.28;30947 B10752\
    .56;31106 B10752.29;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;28733 B107\
    52.80;32809 B10752.36;29956 B10752.60;33892 B10752.37;37162 B10752.72;38772 B10752.40;37523 B1\
    0752.62;39813 B10752.109;38974 B10752.78;39065 B10752.44;39836 B10752.64;39873 B10752.45;4006\
    3 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-910061) 67108864, degreeTerms% "08956 1;08959 -\
    1;22509 -1;22856 -1;26464 -1;26914 -1;26470 -1;26922 -1;28970 -1;30834 -1;30336 -1;30673 -1;36\
    822 -1;36916 -1;36830 -1;36924 -1;37933 -1;37987 -1;37019 -1;38200 -1;37144 -1;38764 -1;37162 \
    -1;38772 -1;37523 -1;39813 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;4\
    0321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08959 B10752.17;22509 B10752.67;22856 B10752.22;26464 B10752.53;26914 B10752.23;26470 B10752.6\
    8;26922 B10752.24;28970 B10752.54;30834 B10752.25;30336 B10752.69;30673 B10752.30;36822 B10752\
    .57;36916 B10752.31;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;37019 B107\
    52.71;38200 B10752.38;37144 B10752.61;38764 B10752.107;37162 B10752.72;38772 B10752.40;37523 B\
    10752.62;39813 B10752.109;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;4006\
    3 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-739903) 67108864, degreeTerms% "08956 1;08958 -\
    1;22587 -1;23086 -1;26783 -1;27128 -1;26789 -1;27137 -1;30947 -1;31106 -1;30336 -1;30673 -1;36\
    822 -1;36916 -1;36830 -1;36924 -1;37933 -1;37987 -1;38363 -1;38414 -1;38965 -1;39056 -1;38974 \
    -1;39065 -1;39836 -1;39873 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;4\
    0321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08958 B10752.17;22587 B10752.75;23086 B10752.26;26783 B10752.55;27128 B10752.27;26789 B10752.7\
    6;27137 B10752.28;30947 B10752.56;31106 B10752.29;30336 B10752.69;30673 B10752.30;36822 B10752\
    .57;36916 B10752.31;36830 B10752.70;36924 B10752.32;37933 B10752.58;37987 B10752.33;38363 B107\
    52.77;38414 B10752.42;38965 B10752.63;39056 B10752.43;38974 B10752.78;39065 B10752.44;39836 B1\
    0752.64;39873 B10752.45;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;40063 \
    B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08956 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-969079) 67108864, degreeTerms% "08956 1;08957 -\
    1;28112 -1;32563 -1;28725 -1;32791 -1;28733 -1;32809 -1;29956 -1;33892 -1;37019 -1;38200 -1;37\
    144 -1;38764 -1;37162 -1;38772 -1;37523 -1;39813 -1;38363 -1;38414 -1;38965 -1;39056 -1;38974 \
    -1;39065 -1;39836 -1;39873 -1;39923 -1;39984 -1;40057 -1;40162 -1;40063 -1;40168 -1;40245 -1;4\
    0321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08957 B10752.17;28112 B10752.79;32563 B10752.34;28725 B10752.59;32791 B10752.35;28733 B10752.8\
    0;32809 B10752.36;29956 B10752.60;33892 B10752.37;37019 B10752.71;38200 B10752.38;37144 B10752\
    .61;38764 B10752.107;37162 B10752.72;38772 B10752.40;37523 B10752.62;39813 B10752.109;38363 B1\
    0752.77;38414 B10752.42;38965 B10752.63;39056 B10752.43;38974 B10752.78;39065 B10752.44;39836 \
    B10752.64;39873 B10752.45;39923 B10752.73;39984 B10752.46;40057 B10752.65;40162 B10752.47;4006\
    3 B10752.74;40168 B10752.48;40245 B10752.66;40321 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3378227) 67108864, degreeTerms% "03428 1;03431 \
    -1;08969 -1;10792 -1;10842 -1;11670 -1;13440 -1;14147 -1;14219 -1;14450 -1;13866 -1;14939 -1;1\
    4979 -1;15328 -1;15477 -1;15599 -1;15617 -1;15769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03431 B10752.0;08969 B10752.81;10792 B10752.82;10842 B10752.83;11670 B10752.84;13440 B107\
      52.102;14147 B10752.86;14219 B10752.87;14450 B10752.88;13866 B10752.5;14939 B10752.6;149\
      79 B10752.7;15328 B10752.8;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10752\
      .16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3338125) 33554432, degreeTerms% "03428 1;03440 \
    -1;06900 -1;10792 -1;08188 -1;11670 -1;10821 -1;14147 -1;11714 -1;14450 -1;13256 -1;14939 -1;1\
    4575 -1;15328 -1;15027 -1;15599 -1;15378 -1;15769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03440 B10752.0;06900 B10752.89;08188 B10752.90;10792 B10752.82;11670 B10752.84;10821 B10752.10\
    6;11714 B10752.92;14147 B10752.86;14450 B10752.88;13256 B10752.2;14575 B10752.123;14939 B10752\
    .6;15328 B10752.8;15027 B10752.10;15378 B10752.118;15599 B10752.14;15769 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-152003) 16777216, degreeTerms% "03428 1;03435 -\
    1;06926 -1;10842 -1;08188 -1;11670 -1;10861 -1;14219 -1;11714 -1;14450 -1;13179 -1;14979 -1;14\
    575 -1;15328 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03435 B10752.0;06926 B10752.94;08188 B10752.90;10842 B10752.83;11670 B10752.84;10861 B10752.11\
    3;11714 B10752.92;14219 B10752.87;14450 B10752.88;13179 B10752.3;14575 B10752.123;14979 B10752\
    .7;15328 B10752.8;15003 B10752.117;15378 B10752.118;15617 B10752.15;15769 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-58301) 8388608, degreeTerms% "03428 1;03430 -1;\
    09071 -1;13440 -1;10821 -1;14147 -1;10861 -1;14219 -1;11714 -1;14450 -1;14001 -1;15477 -1;1502\
    7 -1;15599 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03430 B10752.0;09071 B10752.96;10821 B10752.106;10861 B10752.113;11714 B10752.92;13440 B10752.\
    102;14147 B10752.86;14219 B10752.87;14450 B10752.88;14001 B10752.116;15027 B10752.10;15003 B10\
    752.117;15378 B10752.118;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03428 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-891005) 67108864, degreeTerms% "03428 1;03429 -\
    1;12052 -1;13866 -1;13256 -1;14939 -1;13179 -1;14979 -1;14575 -1;15328 -1;14001 -1;15477 -1;15\
    027 -1;15599 -1;15003 -1;15617 -1;15378 -1;15769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03429 B10752.0;12052 B10752.124;13256 B10752.2;13179 B10752.3;14575 B10752.123;13866 B107\
      52.5;14939 B10752.6;14979 B10752.7;15328 B10752.8;14001 B10752.116;15027 B10752.10;1500\
      3 B10752.117;15378 B10752.118;15477 B10752.105;15599 B10752.14;15617 B10752.15;15769 B10\
      752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-167431) 8388608, degreeTerms% "08963 1;0896\
    9 -1;17831 -1;19670 -1;19677 -1;21003 -1;22860 -1;26915 -1;26924 -1;30835 -1;23082 -1;2712\
    7 -1;27135 -1;31105 -1;30676 -1;36917 -1;36925 -1;37988 -1;32564 -1;32792 -1;32817 -1;3389\
    3 -1;38201 -1;38765 -1;38773 -1;39814 -1;38413 -1;39055 -1;39064 -1;39872 -1;39985 -1;4016\
    3 -1;40169 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08969 B10752.17;17831 B10752.18;19670 B10752.19;19677 B10752.20;21003 B10752.21;22860 B10752.2\
    2;26915 B10752.23;26924 B10752.24;30835 B10752.25;23082 B10752.26;27127 B10752.27;27135 B10752\
    .28;31105 B10752.29;30676 B10752.30;36917 B10752.31;36925 B10752.32;37988 B10752.33;32564 B107\
    52.34;32792 B10752.35;32817 B10752.36;33893 B10752.37;38201 B10752.38;38765 B10752.107;38773 B\
    10752.40;39814 B10752.109;38413 B10752.42;39055 B10752.43;39064 B10752.44;39872 B10752.45;3998\
    5 B10752.46;40163 B10752.47;40169 B10752.48;40322 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-49843) 2097152, degreeTerms% "08963 1;0896\
    8 -1;18566 -1;19670 -1;20396 -1;21003 -1;26465 -1;26915 -1;28972 -1;30835 -1;26781 -1;2712\
    7 -1;30946 -1;31105 -1;36823 -1;36917 -1;37934 -1;37988 -1;28726 -1;32792 -1;29957 -1;3389\
    3 -1;37145 -1;38765 -1;37524 -1;39814 -1;38964 -1;39055 -1;39835 -1;39872 -1;40058 -1;4016\
    3 -1;40246 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08968 B10752.17;18566 B10752.51;19670 B10752.19;20396 B10752.52;21003 B10752.21;26465 B10752.5\
    3;26915 B10752.23;28972 B10752.54;30835 B10752.25;26781 B10752.55;27127 B10752.27;30946 B10752\
    .56;31105 B10752.29;36823 B10752.57;36917 B10752.31;37934 B10752.58;37988 B10752.33;28726 B107\
    52.59;32792 B10752.35;29957 B10752.60;33893 B10752.37;37145 B10752.61;38765 B10752.107;37524 B\
    10752.62;39814 B10752.109;38964 B10752.63;39055 B10752.43;39835 B10752.64;39872 B10752.45;4005\
    8 B10752.65;40163 B10752.47;40246 B10752.66;40322 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1584365) 67108864, degreeTerms% "08963 1;0\
    8967 -1;18586 -1;19677 -1;20396 -1;21003 -1;26472 -1;26924 -1;28972 -1;30835 -1;26787 -1;2\
    7135 -1;30946 -1;31105 -1;36831 -1;36925 -1;37934 -1;37988 -1;28748 -1;32817 -1;29957 -1;3\
    3893 -1;37170 -1;38773 -1;37524 -1;39814 -1;38973 -1;39064 -1;39835 -1;39872 -1;40064 -1;4\
    0169 -1;40246 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08967 B10752.17;18586 B10752.99;19677 B10752.20;20396 B10752.52;21003 B10752.21;26472 B10752.6\
    8;26924 B10752.24;28972 B10752.54;30835 B10752.25;26787 B10752.76;27135 B10752.28;30946 B10752\
    .56;31105 B10752.29;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;28748 B107\
    52.80;32817 B10752.36;29957 B10752.60;33893 B10752.37;37170 B10752.72;38773 B10752.40;37524 B1\
    0752.62;39814 B10752.109;38973 B10752.78;39064 B10752.44;39835 B10752.64;39872 B10752.45;4006\
    4 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1124681) 67108864, degreeTerms% "08963 1;0\
    8966 -1;22513 -1;22860 -1;26465 -1;26915 -1;26472 -1;26924 -1;28972 -1;30835 -1;30339 -1;3\
    0676 -1;36823 -1;36917 -1;36831 -1;36925 -1;37934 -1;37988 -1;37020 -1;38201 -1;37145 -1;3\
    8765 -1;37170 -1;38773 -1;37524 -1;39814 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;4\
    0169 -1;40246 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08966 B10752.17;22513 B10752.67;22860 B10752.22;26465 B10752.53;26915 B10752.23;26472 B10752.6\
    8;26924 B10752.24;28972 B10752.54;30835 B10752.25;30339 B10752.69;30676 B10752.30;36823 B10752\
    .57;36917 B10752.31;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;37020 B107\
    52.71;38201 B10752.38;37145 B10752.61;38765 B10752.107;37170 B10752.72;38773 B10752.40;37524 B\
    10752.62;39814 B10752.109;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;4006\
    4 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-774375) 67108864, degreeTerms% "08963 1;08\
    965 -1;22583 -1;23082 -1;26781 -1;27127 -1;26787 -1;27135 -1;30946 -1;31105 -1;30339 -1;30\
    676 -1;36823 -1;36917 -1;36831 -1;36925 -1;37934 -1;37988 -1;38362 -1;38413 -1;38964 -1;39\
    055 -1;38973 -1;39064 -1;39835 -1;39872 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;40\
    169 -1;40246 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08965 B10752.17;22583 B10752.75;23082 B10752.26;26781 B10752.55;27127 B10752.27;26787 B10752.7\
    6;27135 B10752.28;30946 B10752.56;31105 B10752.29;30339 B10752.69;30676 B10752.30;36823 B10752\
    .57;36917 B10752.31;36831 B10752.70;36925 B10752.32;37934 B10752.58;37988 B10752.33;38362 B107\
    52.77;38413 B10752.42;38964 B10752.63;39055 B10752.43;38973 B10752.78;39064 B10752.44;39835 B1\
    0752.64;39872 B10752.45;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;40064 \
    B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08963 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1529205) 67108864, degreeTerms% "08963 1;0\
    8964 -1;28113 -1;32564 -1;28726 -1;32792 -1;28748 -1;32817 -1;29957 -1;33893 -1;37020 -1;3\
    8201 -1;37145 -1;38765 -1;37170 -1;38773 -1;37524 -1;39814 -1;38362 -1;38413 -1;38964 -1;3\
    9055 -1;38973 -1;39064 -1;39835 -1;39872 -1;39924 -1;39985 -1;40058 -1;40163 -1;40064 -1;4\
    0169 -1;40246 -1;40322 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08964 B10752.17;28113 B10752.79;32564 B10752.34;28726 B10752.59;32792 B10752.35;28748 B10752.8\
    0;32817 B10752.36;29957 B10752.60;33893 B10752.37;37020 B10752.71;38201 B10752.38;37145 B10752\
    .61;38765 B10752.107;37170 B10752.72;38773 B10752.40;37524 B10752.62;39814 B10752.109;38362 B1\
    0752.77;38413 B10752.42;38964 B10752.63;39055 B10752.43;38973 B10752.78;39064 B10752.44;39835 \
    B10752.64;39872 B10752.45;39924 B10752.73;39985 B10752.46;40058 B10752.65;40163 B10752.47;4006\
    4 B10752.74;40169 B10752.48;40246 B10752.66;40322 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-228199) 33554432, degreeTerms% "03511 1;03513 \
    -1;08975 -1;10896 -2;11754 -1;13393 -1;14304 -2;14484 -1;13900 -1;15107 -2;15416 -1;15426 -1;1\
    5696 -2;15796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03513 B10752.0;08975 B10752.96;10896 B10752.91;10896 B10752.113;11754 B10752.92;13393 B10752.8\
    5;14304 B10752.86;14304 B10752.87;14484 B10752.88;13900 B10752.9;15107 B10752.93;15107 B10752.\
    117;15416 B10752.110;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-102693) 67108864, degreeTerms% "03511 1;03517 -\
    1;07008 -1;10896 -1;08225 -1;11754 -1;10894 -1;14304 -1;11753 -1;14484 -1;13385 -1;15107 -1;14\
    594 -1;15416 -1;15103 -1;15696 -1;15413 -1;15796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03517 B10752.125;07008 B10752.89;08225 B10752.90;10894 B10752.82;11753 B10752.84;10896 B10752.\
    91;11754 B10752.92;14304 B10752.86;14484 B10752.88;13385 B10752.2;14594 B10752.4;15103 B10752.\
    6;15413 B10752.8;15107 B10752.93;15416 B10752.110;15696 B10752.14;15796 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-102693) 67108864, degreeTerms% "03511 1;03517 -\
    1;07008 -1;10896 -1;08225 -1;11754 -1;10894 -1;14304 -1;11753 -1;14484 -1;13385 -1;15107 -1;14\
    594 -1;15416 -1;15103 -1;15696 -1;15413 -1;15796 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-936921) 67108864, degreeTerms% "03511 1;03514 -\
    1;08973 -1;13393 -1;10894 -2;14304 -2;11753 -1;14484 -1;13897 -1;15426 -1;15103 -2;15696 -2;15\
    413 -1;15796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03514 B10752.0;08973 B10752.81;10894 B10752.82;10894 B10752.83;11753 B10752.84;13393 B107\
      52.85;14304 B10752.86;14304 B10752.87;14484 B10752.88;13897 B10752.5;15103 B10752.6;1510\
      3 B10752.7;15413 B10752.8;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.1\
      6"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03511 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-63413) 16777216, degreeTerms% "03511 1;0351\
    2 -1;12134 -1;13900 -1;13385 -2;15107 -2;14594 -1;15416 -1;13897 -1;15426 -1;15103 -2;1569\
    6 -2;15413 -1;15796 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03512 B10752.0;12134 B10752.1;13385 B10752.2;13385 B10752.3;14594 B10752.4;13897 B10752.5;1510\
    3 B10752.6;15103 B10752.7;15413 B10752.8;13900 B10752.9;15107 B10752.93;15107 B10752.117;1541\
    6 B10752.110;15426 B10752.13;15696 B10752.14;15696 B10752.15;15796 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (33653) 67108864, degreeTerms% "08970 1;0897\
    5 -1;17832 -1;19681 -2;21004 -1;22843 -1;26928 -2;30837 -1;23087 -1;27151 -2;31116 -1;3065\
    9 -1;36930 -2;37989 -1;32584 -1;32849 -2;33929 -1;38202 -1;38776 -2;39815 -1;38415 -1;3906\
    8 -2;39874 -1;39986 -1;40172 -2;40323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08975 B10752.17;17832 B10752.18;19681 B10752.19;19681 B10752.20;21004 B10752.21;22843 B10752.2\
    2;26928 B10752.23;26928 B10752.24;30837 B10752.25;23087 B10752.26;27151 B10752.27;27151 B10752\
    .28;31116 B10752.29;30659 B10752.30;36930 B10752.31;36930 B10752.32;37989 B10752.33;32584 B107\
    52.34;32849 B10752.35;32849 B10752.36;33929 B10752.37;38202 B10752.38;38776 B10752.39;38776 B1\
    0752.40;39815 B10752.41;38415 B10752.42;39068 B10752.43;39068 B10752.44;39874 B10752.45;39986 \
    B10752.46;40172 B10752.47;40172 B10752.48;40323 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-371519) 67108864, degreeTerms% "08970 1;08974 -\
    1;18602 -1;19681 -1;20411 -1;21004 -1;26466 -1;26928 -1;28997 -1;30837 -1;26794 -1;27151 -1;30\
    949 -1;31116 -1;36825 -1;36930 -1;37937 -1;37989 -1;28774 -1;32849 -1;29985 -1;33929 -1;37195 \
    -1;38776 -1;37539 -1;39815 -1;38977 -1;39068 -1;39837 -1;39874 -1;40067 -1;40172 -1;40247 -1;4\
    0323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08974 B10752.50;18602 B10752.51;19681 B10752.19;20411 B10752.52;21004 B10752.21;26466 B10752.9\
    7;26928 B10752.23;28997 B10752.54;30837 B10752.25;26794 B10752.55;27151 B10752.27;30949 B10752\
    .56;31116 B10752.29;36825 B10752.98;36930 B10752.31;37937 B10752.58;37989 B10752.33;28774 B107\
    52.59;32849 B10752.35;29985 B10752.60;33929 B10752.37;37195 B10752.61;38776 B10752.39;37539 B1\
    0752.62;39815 B10752.41;38977 B10752.63;39068 B10752.43;39837 B10752.64;39874 B10752.45;40067 \
    B10752.65;40172 B10752.47;40247 B10752.66;40323 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-371519) 67108864, degreeTerms% "08970 1;08974 -\
    1;18602 -1;19681 -1;20411 -1;21004 -1;26466 -1;26928 -1;28997 -1;30837 -1;26794 -1;27151 -1;30\
    949 -1;31116 -1;36825 -1;36930 -1;37937 -1;37989 -1;28774 -1;32849 -1;29985 -1;33929 -1;37195 \
    -1;38776 -1;37539 -1;39815 -1;38977 -1;39068 -1;39837 -1;39874 -1;40067 -1;40172 -1;40247 -1;4\
    0323 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-782133) 67108864, degreeTerms% "08970 1;08973 -\
    1;22500 -1;22843 -1;26466 -2;26928 -2;28997 -1;30837 -1;30324 -1;30659 -1;36825 -2;36930 -2;37\
    937 -1;37989 -1;37030 -1;38202 -1;37195 -2;38776 -2;37539 -1;39815 -1;39925 -1;39986 -1;40067 \
    -2;40172 -2;40247 -1;40323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08973 B10752.17;22500 B10752.67;22843 B10752.22;26466 B10752.97;26928 B10752.23;26466 B10752.1\
    26;26928 B10752.24;28997 B10752.54;30837 B10752.25;30324 B10752.69;30659 B10752.30;36825 B1075\
    2.98;36930 B10752.31;36825 B10752.127;36930 B10752.32;37937 B10752.58;37989 B10752.33;37030 B1\
    0752.71;38202 B10752.38;37195 B10752.61;38776 B10752.39;37195 B10752.72;38776 B10752.40;37539 \
    B10752.62;39815 B10752.41;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;4006\
    7 B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (31665) 67108864, degreeTerms% "08970 1;0897\
    2 -1;22588 -1;23087 -1;26794 -2;27151 -2;30949 -1;31116 -1;30324 -1;30659 -1;36825 -2;3693\
    0 -2;37937 -1;37989 -1;38364 -1;38415 -1;38977 -2;39068 -2;39837 -1;39874 -1;39925 -1;3998\
    6 -1;40067 -2;40172 -2;40247 -1;40323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08972 B10752.17;22588 B10752.75;23087 B10752.26;26794 B10752.55;27151 B10752.27;26794 B10752.7\
    6;27151 B10752.28;30949 B10752.56;31116 B10752.29;30324 B10752.69;30659 B10752.30;36825 B10752\
    .98;36930 B10752.31;36825 B10752.127;36930 B10752.32;37937 B10752.58;37989 B10752.33;38364 B10\
    752.77;38415 B10752.42;38977 B10752.63;39068 B10752.43;38977 B10752.78;39068 B10752.44;39837 B\
    10752.64;39874 B10752.45;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;4006\
    7 B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08970 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6835) 2097152, degreeTerms% "08970 1;08971 \
    -1;28134 -1;32584 -1;28774 -2;32849 -2;29985 -1;33929 -1;37030 -1;38202 -1;37195 -2;38776 \
    -2;37539 -1;39815 -1;38364 -1;38415 -1;38977 -2;39068 -2;39837 -1;39874 -1;39925 -1;39986 \
    -1;40067 -2;40172 -2;40247 -1;40323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08971 B10752.17;28134 B10752.79;32584 B10752.34;28774 B10752.59;32849 B10752.35;28774 B10752.8\
    0;32849 B10752.36;29985 B10752.60;33929 B10752.37;37030 B10752.71;38202 B10752.38;37195 B10752\
    .61;38776 B10752.39;37195 B10752.72;38776 B10752.40;37539 B10752.62;39815 B10752.41;38364 B107\
    52.77;38415 B10752.42;38977 B10752.63;39068 B10752.43;38977 B10752.78;39068 B10752.44;39837 B1\
    0752.64;39874 B10752.45;39925 B10752.73;39986 B10752.46;40067 B10752.65;40172 B10752.47;40067 \
    B10752.74;40172 B10752.48;40247 B10752.66;40323 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-661817) 67108864, degreeTerms% "08976 1;08981 \
    -1;17833 -1;19683 -2;21006 -1;22846 -1;26930 -2;30839 -1;23089 -1;27152 -2;31117 -1;30662 -1;3\
    6931 -2;37990 -1;32582 -1;32847 -2;33927 -1;38203 -1;38777 -2;39816 -1;38416 -1;39069 -2;3987\
    5 -1;39987 -1;40173 -2;40324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08981 B10752.17;17833 B10752.18;19683 B10752.19;19683 B10752.20;21006 B10752.21;22846 B10752.2\
    2;26930 B10752.23;26930 B10752.24;30839 B10752.25;23089 B10752.26;27152 B10752.27;27152 B10752\
    .28;31117 B10752.29;30662 B10752.30;36931 B10752.31;36931 B10752.32;37990 B10752.33;32582 B107\
    52.34;32847 B10752.35;32847 B10752.36;33927 B10752.37;38203 B10752.38;38777 B10752.39;38777 B1\
    0752.40;39816 B10752.41;38416 B10752.42;39069 B10752.43;39069 B10752.44;39875 B10752.45;39987 \
    B10752.46;40173 B10752.47;40173 B10752.48;40324 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-225683) 33554432, degreeTerms% "08976 1;08\
    980 -1;18603 -1;19683 -1;20412 -1;21006 -1;26468 -1;26930 -1;28998 -1;30839 -1;26795 -1;27\
    152 -1;30950 -1;31117 -1;36827 -1;36931 -1;37938 -1;37990 -1;28771 -1;32847 -1;29983 -1;33\
    927 -1;37196 -1;38777 -1;37540 -1;39816 -1;38978 -1;39069 -1;39838 -1;39875 -1;40068 -1;40\
    173 -1;40248 -1;40324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08980 B10752.50;18603 B10752.51;19683 B10752.19;20412 B10752.52;21006 B10752.21;26468 B10752.9\
    7;26930 B10752.23;28998 B10752.54;30839 B10752.25;26795 B10752.55;27152 B10752.27;30950 B10752\
    .56;31117 B10752.29;36827 B10752.98;36931 B10752.31;37938 B10752.58;37990 B10752.33;28771 B107\
    52.59;32847 B10752.35;29983 B10752.60;33927 B10752.37;37196 B10752.61;38777 B10752.39;37540 B1\
    0752.62;39816 B10752.41;38978 B10752.63;39069 B10752.43;39838 B10752.64;39875 B10752.45;40068 \
    B10752.65;40173 B10752.47;40248 B10752.66;40324 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-225683) 33554432, degreeTerms% "08976 1;08\
    980 -1;18603 -1;19683 -1;20412 -1;21006 -1;26468 -1;26930 -1;28998 -1;30839 -1;26795 -1;27\
    152 -1;30950 -1;31117 -1;36827 -1;36931 -1;37938 -1;37990 -1;28771 -1;32847 -1;29983 -1;33\
    927 -1;37196 -1;38777 -1;37540 -1;39816 -1;38978 -1;39069 -1;39838 -1;39875 -1;40068 -1;40\
    173 -1;40248 -1;40324 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1483805) 67108864, degreeTerms% "08976 1;0\
    8979 -1;22502 -1;22846 -1;26468 -2;26930 -2;28998 -1;30839 -1;30326 -1;30662 -1;36827 -2;3\
    6931 -2;37938 -1;37990 -1;37031 -1;38203 -1;37196 -2;38777 -2;37540 -1;39816 -1;39926 -1;3\
    9987 -1;40068 -2;40173 -2;40248 -1;40324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08979 B10752.17;22502 B10752.67;22846 B10752.22;26468 B10752.97;26930 B10752.23;26468 B10752.1\
    26;26930 B10752.24;28998 B10752.54;30839 B10752.25;30326 B10752.69;30662 B10752.30;36827 B1075\
    2.98;36931 B10752.31;36827 B10752.127;36931 B10752.32;37938 B10752.58;37990 B10752.33;37031 B1\
    0752.71;38203 B10752.38;37196 B10752.61;38777 B10752.39;37196 B10752.72;38777 B10752.40;37540 \
    B10752.62;39816 B10752.41;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;4006\
    8 B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-185811) 33554432, degreeTerms% "08976 1;08978 \
    -1;22589 -1;23089 -1;26795 -2;27152 -2;30950 -1;31117 -1;30326 -1;30662 -1;36827 -2;36931 -2;3\
    7938 -1;37990 -1;38365 -1;38416 -1;38978 -2;39069 -2;39838 -1;39875 -1;39926 -1;39987 -1;4006\
    8 -2;40173 -2;40248 -1;40324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08978 B10752.17;22589 B10752.75;23089 B10752.26;26795 B10752.55;27152 B10752.27;26795 B10752.7\
    6;27152 B10752.28;30950 B10752.56;31117 B10752.29;30326 B10752.69;30662 B10752.30;36827 B10752\
    .98;36931 B10752.31;36827 B10752.127;36931 B10752.32;37938 B10752.58;37990 B10752.33;38365 B10\
    752.77;38416 B10752.42;38978 B10752.63;39069 B10752.43;38978 B10752.78;39069 B10752.44;39838 B\
    10752.64;39875 B10752.45;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;4006\
    8 B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08976 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-588367) 67108864, degreeTerms% "08976 1;08977 \
    -1;28131 -1;32582 -1;28771 -2;32847 -2;29983 -1;33927 -1;37031 -1;38203 -1;37196 -2;38777 -2;3\
    7540 -1;39816 -1;38365 -1;38416 -1;38978 -2;39069 -2;39838 -1;39875 -1;39926 -1;39987 -1;4006\
    8 -2;40173 -2;40248 -1;40324 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08977 B10752.17;28131 B10752.79;32582 B10752.34;28771 B10752.59;32847 B10752.35;28771 B10752.8\
    0;32847 B10752.36;29983 B10752.60;33927 B10752.37;37031 B10752.71;38203 B10752.38;37196 B10752\
    .61;38777 B10752.39;37196 B10752.72;38777 B10752.40;37540 B10752.62;39816 B10752.41;38365 B107\
    52.77;38416 B10752.42;38978 B10752.63;39069 B10752.43;38978 B10752.78;39069 B10752.44;39838 B1\
    0752.64;39875 B10752.45;39926 B10752.73;39987 B10752.46;40068 B10752.65;40173 B10752.47;40068 \
    B10752.74;40173 B10752.48;40248 B10752.66;40324 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10848


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9747) 67108864, degreeTerms% "03326 1;03328 -1;\
    08987 -1;10784 -2;11634 -1;13409 -1;14092 -2;14417 -1;13925 -1;14945 -2;15286 -1;15453 -1;1556\
    1 -2;15735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03328 B10752.0;08987 B10752.96;10784 B10752.106;10784 B10752.95;11634 B10752.92;13409 B10752.1\
    02;14092 B10752.86;14092 B10752.87;14417 B10752.88;13925 B10752.9;14945 B10752.10;14945 B10752\
    .11;15286 B10752.110;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (36987) 8388608, degreeTerms% "03326 1;03332 -1;0\
    6852 -1;10784 -1;08155 -1;11634 -1;10783 -1;14092 -1;11633 -1;14417 -1;13229 -1;14945 -1;1454\
    9 -1;15286 -1;14942 -1;15561 -1;15283 -1;15735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03332 B10752.125;06852 B10752.89;08155 B10752.90;10783 B10752.100;11633 B10752.84;10784 B10752\
    .106;11634 B10752.92;14092 B10752.86;14417 B10752.88;13229 B10752.2;14549 B10752.4;14942 B1075\
    2.103;15283 B10752.8;14945 B10752.10;15286 B10752.110;15561 B10752.14;15735 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (36987) 8388608, degreeTerms% "03326 1;03332 -1;0\
    6852 -1;10784 -1;08155 -1;11634 -1;10783 -1;14092 -1;11633 -1;14417 -1;13229 -1;14945 -1;1454\
    9 -1;15286 -1;14942 -1;15561 -1;15283 -1;15735 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1382779) 67108864, degreeTerms% "03326 1;03329 \
    -1;08985 -1;13409 -1;10783 -2;14092 -2;11633 -1;14417 -1;13922 -1;15453 -1;14942 -2;15561 -2;1\
    5283 -1;15735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03329 B10752.0;08985 B10752.81;10783 B10752.100;10783 B10752.101;11633 B10752.84;13409 B10752.\
    102;14092 B10752.86;14092 B10752.87;14417 B10752.88;13922 B10752.5;14942 B10752.103;14942 B107\
    52.104;15283 B10752.8;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03326 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-280069) 67108864, degreeTerms% "03326 1;03327 -\
    1;12098 -1;13925 -1;13229 -2;14945 -2;14549 -1;15286 -1;13922 -1;15453 -1;14942 -2;15561 -2;15\
    283 -1;15735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03327 B10752.0;12098 B10752.1;13229 B10752.2;13229 B10752.3;14549 B10752.4;13922 B10752.5;1494\
    2 B10752.103;14942 B10752.104;15283 B10752.8;13925 B10752.9;14945 B10752.10;14945 B10752.11;15\
    286 B10752.110;15453 B10752.105;15561 B10752.14;15561 B10752.15;15735 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-542211) 67108864, degreeTerms% "08982 1;08987 -\
    1;17834 -1;19684 -2;21007 -1;22849 -1;26931 -2;30840 -1;23092 -1;27153 -2;31118 -1;30667 -1;36\
    932 -2;37991 -1;32557 -1;32784 -2;33884 -1;38206 -1;38756 -2;39806 -1;38419 -1;39073 -2;39878 \
    -1;39988 -1;40174 -2;40325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08987 B10752.17;17834 B10752.18;19684 B10752.19;19684 B10752.20;21007 B10752.21;22849 B10752.2\
    2;26931 B10752.23;26931 B10752.24;30840 B10752.25;23092 B10752.26;27153 B10752.27;27153 B10752\
    .28;31118 B10752.29;30667 B10752.30;36932 B10752.31;36932 B10752.32;37991 B10752.33;32557 B107\
    52.34;32784 B10752.35;32784 B10752.36;33884 B10752.37;38206 B10752.38;38756 B10752.107;38756 B\
    10752.108;39806 B10752.109;38419 B10752.42;39073 B10752.43;39073 B10752.44;39878 B10752.45;399\
    88 B10752.46;40174 B10752.47;40174 B10752.48;40325 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-368599) 33554432, degreeTerms% "08982 1;08986 -\
    1;18572 -1;19684 -1;20389 -1;21007 -1;26470 -1;26931 -1;28962 -1;30840 -1;26797 -1;27153 -1;30\
    951 -1;31118 -1;36830 -1;36932 -1;37939 -1;37991 -1;28719 -1;32784 -1;29948 -1;33884 -1;37135 \
    -1;38756 -1;37515 -1;39806 -1;38982 -1;39073 -1;39841 -1;39878 -1;40069 -1;40174 -1;40249 -1;4\
    0325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08986 B10752.50;18572 B10752.51;19684 B10752.19;20389 B10752.52;21007 B10752.21;26470 B10752.9\
    7;26931 B10752.23;28962 B10752.54;30840 B10752.25;26797 B10752.55;27153 B10752.27;30951 B10752\
    .56;31118 B10752.29;36830 B10752.98;36932 B10752.31;37939 B10752.58;37991 B10752.33;28719 B107\
    52.59;32784 B10752.35;29948 B10752.60;33884 B10752.37;37135 B10752.61;38756 B10752.107;37515 B\
    10752.62;39806 B10752.109;38982 B10752.63;39073 B10752.43;39841 B10752.64;39878 B10752.45;4006\
    9 B10752.65;40174 B10752.47;40249 B10752.66;40325 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-368599) 33554432, degreeTerms% "08982 1;08986 -\
    1;18572 -1;19684 -1;20389 -1;21007 -1;26470 -1;26931 -1;28962 -1;30840 -1;26797 -1;27153 -1;30\
    951 -1;31118 -1;36830 -1;36932 -1;37939 -1;37991 -1;28719 -1;32784 -1;29948 -1;33884 -1;37135 \
    -1;38756 -1;37515 -1;39806 -1;38982 -1;39073 -1;39841 -1;39878 -1;40069 -1;40174 -1;40249 -1;4\
    0325 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-137045) 16777216, degreeTerms% "08982 1;08985 -\
    1;22503 -1;22849 -1;26470 -2;26931 -2;28962 -1;30840 -1;30331 -1;30667 -1;36830 -2;36932 -2;37\
    939 -1;37991 -1;37012 -1;38206 -1;37135 -2;38756 -2;37515 -1;39806 -1;39927 -1;39988 -1;40069 \
    -2;40174 -2;40249 -1;40325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08985 B10752.17;22503 B10752.67;22849 B10752.22;26470 B10752.97;26931 B10752.23;26470 B10752.1\
    26;26931 B10752.24;28962 B10752.54;30840 B10752.25;30331 B10752.69;30667 B10752.30;36830 B1075\
    2.98;36932 B10752.31;36830 B10752.127;36932 B10752.32;37939 B10752.58;37991 B10752.33;37012 B1\
    0752.71;38206 B10752.38;37135 B10752.61;38756 B10752.107;37135 B10752.72;38756 B10752.108;3751\
    5 B10752.62;39806 B10752.109;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;4\
    0069 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-334367) 67108864, degreeTerms% "08982 1;08984 -\
    1;22592 -1;23092 -1;26797 -2;27153 -2;30951 -1;31118 -1;30331 -1;30667 -1;36830 -2;36932 -2;37\
    939 -1;37991 -1;38368 -1;38419 -1;38982 -2;39073 -2;39841 -1;39878 -1;39927 -1;39988 -1;40069 \
    -2;40174 -2;40249 -1;40325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08984 B10752.17;22592 B10752.75;23092 B10752.26;26797 B10752.55;27153 B10752.27;26797 B10752.7\
    6;27153 B10752.28;30951 B10752.56;31118 B10752.29;30331 B10752.69;30667 B10752.30;36830 B10752\
    .98;36932 B10752.31;36830 B10752.127;36932 B10752.32;37939 B10752.58;37991 B10752.33;38368 B10\
    752.77;38419 B10752.42;38982 B10752.63;39073 B10752.43;38982 B10752.78;39073 B10752.44;39841 B\
    10752.64;39878 B10752.45;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;4006\
    9 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08982 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-56495) 33554432, degreeTerms% "08982 1;08983 -\
    1;28107 -1;32557 -1;28719 -2;32784 -2;29948 -1;33884 -1;37012 -1;38206 -1;37135 -2;38756 -2;37\
    515 -1;39806 -1;38368 -1;38419 -1;38982 -2;39073 -2;39841 -1;39878 -1;39927 -1;39988 -1;40069 \
    -2;40174 -2;40249 -1;40325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08983 B10752.17;28107 B10752.79;32557 B10752.34;28719 B10752.59;32784 B10752.35;28719 B10752.8\
    0;32784 B10752.36;29948 B10752.60;33884 B10752.37;37012 B10752.71;38206 B10752.38;37135 B10752\
    .61;38756 B10752.107;37135 B10752.72;38756 B10752.108;37515 B10752.62;39806 B10752.109;38368 B\
    10752.77;38419 B10752.42;38982 B10752.63;39073 B10752.43;38982 B10752.78;39073 B10752.44;3984\
    1 B10752.64;39878 B10752.45;39927 B10752.73;39988 B10752.46;40069 B10752.65;40174 B10752.47;40\
    069 B10752.74;40174 B10752.48;40249 B10752.66;40325 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (33521) 33554432, degreeTerms% "03446 1;0344\
    8 -1;08994 -1;10816 -1;10908 -1;11722 -1;13399 -1;14153 -1;14264 -1;14456 -1;13932 -1;1503\
    8 -1;15112 -1;15398 -1;15432 -1;15605 -1;15672 -1;15775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03448 B10752.0;08994 B10752.96;10816 B10752.91;10908 B10752.95;11722 B10752.92;13399 B107\
      52.85;14153 B10752.86;14264 B10752.87;14456 B10752.88;13932 B10752.9;15038 B10752.93;151\
      12 B10752.11;15398 B10752.12;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B1075\
      2.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-49461) 33554432, degreeTerms% "03446 1;03460 -\
    1;06906 -1;10816 -1;08193 -1;11722 -1;10769 -1;14153 -1;11676 -1;14456 -1;13283 -1;15038 -1;14\
    582 -1;15398 -1;14928 -1;15605 -1;15346 -1;15775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03460 B10752.0;06906 B10752.89;08193 B10752.90;10769 B10752.82;11676 B10752.84;10816 B107\
      52.91;11722 B10752.92;14153 B10752.86;14456 B10752.88;13283 B10752.2;14582 B10752.4;1492\
      8 B10752.6;15346 B10752.8;15038 B10752.93;15398 B10752.12;15605 B10752.14;15775 B10752.1\
      6"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-237879) 67108864, degreeTerms% "03446 1;03455 \
    -1;06989 -1;10908 -1;08193 -1;11722 -1;10880 -1;14264 -1;11676 -1;14456 -1;13378 -1;15112 -1;1\
    4582 -1;15398 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03455 B10752.0;06989 B10752.94;08193 B10752.90;10880 B10752.83;11676 B10752.84;10908 B107\
      52.95;11722 B10752.92;14264 B10752.87;14456 B10752.88;13378 B10752.3;14582 B10752.4;1505\
      8 B10752.7;15346 B10752.8;15112 B10752.11;15398 B10752.12;15672 B10752.15;15775 B10752.1\
      6"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (65083) 67108864, degreeTerms% "03446 1;0345\
    1 -1;08924 -1;13399 -1;10769 -1;14153 -1;10880 -1;14264 -1;11676 -1;14456 -1;13841 -1;1543\
    2 -1;14928 -1;15605 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03451 B10752.0;08924 B10752.81;10769 B10752.82;10880 B10752.83;11676 B10752.84;13399 B107\
      52.85;14153 B10752.86;14264 B10752.87;14456 B10752.88;13841 B10752.5;14928 B10752.6;1505\
      8 B10752.7;15346 B10752.8;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B10752.1\
      6"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03446 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-35379) 67108864, degreeTerms% "03446 1;03447 -\
    1;12127 -1;13932 -1;13283 -1;15038 -1;13378 -1;15112 -1;14582 -1;15398 -1;13841 -1;15432 -1;14\
    928 -1;15605 -1;15058 -1;15672 -1;15346 -1;15775 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03447 B10752.0;12127 B10752.1;13283 B10752.2;13378 B10752.3;14582 B10752.4;13841 B10752.5;1492\
    8 B10752.6;15058 B10752.7;15346 B10752.8;13932 B10752.9;15038 B10752.93;15112 B10752.11;15398 \
    B10752.12;15432 B10752.13;15605 B10752.14;15672 B10752.15;15775 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10848
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-493825) 33554432, degreeTerms% "08988 1;08994 -\
    1;17835 -1;19685 -1;19688 -1;21008 -1;22847 -1;26932 -1;26935 -1;30841 -1;23093 -1;27156 -1;27\
    158 -1;31121 -1;30663 -1;36933 -1;36935 -1;37992 -1;32573 -1;32814 -1;32835 -1;33914 -1;38207 \
    -1;38780 -1;38782 -1;39819 -1;38421 -1;39075 -1;39077 -1;39880 -1;39989 -1;40175 -1;40177 -1;4\
    0326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08994 B10752.17;17835 B10752.18;19685 B10752.19;19688 B10752.20;21008 B10752.21;22847 B10752.2\
    2;26932 B10752.23;26935 B10752.24;30841 B10752.25;23093 B10752.26;27156 B10752.27;27158 B10752\
    .28;31121 B10752.29;30663 B10752.30;36933 B10752.31;36935 B10752.32;37992 B10752.33;32573 B107\
    52.34;32814 B10752.35;32835 B10752.36;33914 B10752.37;38207 B10752.38;38780 B10752.107;38782 B\
    10752.40;39819 B10752.109;38421 B10752.42;39075 B10752.43;39077 B10752.44;39880 B10752.45;3998\
    9 B10752.46;40175 B10752.47;40177 B10752.48;40326 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-842901) 67108864, degreeTerms% "08988 1;08993 -\
    1;18580 -1;19685 -1;20403 -1;21008 -1;26469 -1;26932 -1;28982 -1;30841 -1;26798 -1;27156 -1;30\
    953 -1;31121 -1;36828 -1;36933 -1;37941 -1;37992 -1;28738 -1;32814 -1;29975 -1;33914 -1;37165 \
    -1;38780 -1;37533 -1;39819 -1;38984 -1;39075 -1;39843 -1;39880 -1;40070 -1;40175 -1;40250 -1;4\
    0326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08993 B10752.17;18580 B10752.51;19685 B10752.19;20403 B10752.52;21008 B10752.21;26469 B10752.9\
    7;26932 B10752.23;28982 B10752.54;30841 B10752.25;26798 B10752.55;27156 B10752.27;30953 B10752\
    .56;31121 B10752.29;36828 B10752.98;36933 B10752.31;37941 B10752.58;37992 B10752.33;28738 B107\
    52.59;32814 B10752.35;29975 B10752.60;33914 B10752.37;37165 B10752.61;38780 B10752.107;37533 B\
    10752.62;39819 B10752.109;38984 B10752.63;39075 B10752.43;39843 B10752.64;39880 B10752.45;4007\
    0 B10752.65;40175 B10752.47;40250 B10752.66;40326 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-623127) 67108864, degreeTerms% "08988 1;08992 -\
    1;18604 -1;19688 -1;20403 -1;21008 -1;26473 -1;26935 -1;28982 -1;30841 -1;26802 -1;27158 -1;30\
    953 -1;31121 -1;36832 -1;36935 -1;37941 -1;37992 -1;28764 -1;32835 -1;29975 -1;33914 -1;37186 \
    -1;38782 -1;37533 -1;39819 -1;38986 -1;39077 -1;39843 -1;39880 -1;40072 -1;40177 -1;40250 -1;4\
    0326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08992 B10752.17;18604 B10752.99;19688 B10752.20;20403 B10752.52;21008 B10752.21;26473 B10752.1\
    26;26935 B10752.24;28982 B10752.54;30841 B10752.25;26802 B10752.76;27158 B10752.28;30953 B1075\
    2.56;31121 B10752.29;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;28764 B1\
    0752.80;32835 B10752.36;29975 B10752.60;33914 B10752.37;37186 B10752.72;38782 B10752.40;37533 \
    B10752.62;39819 B10752.109;38986 B10752.78;39077 B10752.44;39843 B10752.64;39880 B10752.45;400\
    72 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-139413) 16777216, degreeTerms% "08988 1;08991 -\
    1;22501 -1;22847 -1;26469 -1;26932 -1;26473 -1;26935 -1;28982 -1;30841 -1;30327 -1;30663 -1;36\
    828 -1;36933 -1;36832 -1;36935 -1;37941 -1;37992 -1;37021 -1;38207 -1;37165 -1;38780 -1;37186 \
    -1;38782 -1;37533 -1;39819 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40177 -1;40250 -1;4\
    0326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08991 B10752.17;22501 B10752.128;22847 B10752.22;26469 B10752.97;26932 B10752.23;26473 B10752.\
    126;26935 B10752.24;28982 B10752.54;30841 B10752.25;30327 B10752.69;30663 B10752.30;36828 B107\
    52.98;36933 B10752.31;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;37021 B\
    10752.129;38207 B10752.38;37165 B10752.61;38780 B10752.107;37186 B10752.72;38782 B10752.40;375\
    33 B10752.62;39819 B10752.109;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;\
    40072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1852271) 67108864, degreeTerms% "08988 1;08\
    990 -1;22593 -1;23093 -1;26798 -1;27156 -1;26802 -1;27158 -1;30953 -1;31121 -1;30327 -1;30\
    663 -1;36828 -1;36933 -1;36832 -1;36935 -1;37941 -1;37992 -1;38370 -1;38421 -1;38984 -1;39\
    075 -1;38986 -1;39077 -1;39843 -1;39880 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40\
    177 -1;40250 -1;40326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08990 B10752.17;22593 B10752.75;23093 B10752.26;26798 B10752.55;27156 B10752.27;26802 B10752.7\
    6;27158 B10752.28;30953 B10752.56;31121 B10752.29;30327 B10752.69;30663 B10752.30;36828 B10752\
    .98;36933 B10752.31;36832 B10752.127;36935 B10752.32;37941 B10752.58;37992 B10752.33;38370 B10\
    752.77;38421 B10752.42;38984 B10752.63;39075 B10752.43;38986 B10752.78;39077 B10752.44;39843 B\
    10752.64;39880 B10752.45;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;4007\
    2 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08988 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-867171) 67108864, degreeTerms% "08988 1;08989 -\
    1;28123 -1;32573 -1;28738 -1;32814 -1;28764 -1;32835 -1;29975 -1;33914 -1;37021 -1;38207 -1;37\
    165 -1;38780 -1;37186 -1;38782 -1;37533 -1;39819 -1;38370 -1;38421 -1;38984 -1;39075 -1;38986 \
    -1;39077 -1;39843 -1;39880 -1;39928 -1;39989 -1;40070 -1;40175 -1;40072 -1;40177 -1;40250 -1;4\
    0326 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08989 B10752.17;28123 B10752.79;32573 B10752.34;28738 B10752.59;32814 B10752.35;28764 B10752.8\
    0;32835 B10752.36;29975 B10752.60;33914 B10752.37;37021 B10752.129;38207 B10752.38;37165 B1075\
    2.61;38780 B10752.107;37186 B10752.72;38782 B10752.40;37533 B10752.62;39819 B10752.109;38370 B\
    10752.77;38421 B10752.42;38984 B10752.63;39075 B10752.43;38986 B10752.78;39077 B10752.44;3984\
    3 B10752.64;39880 B10752.45;39928 B10752.73;39989 B10752.46;40070 B10752.65;40175 B10752.47;40\
    072 B10752.74;40177 B10752.48;40250 B10752.66;40326 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4929823) 67108864, degreeTerms% "03495 1;03497 \
    -1;09001 -1;10849 -1;10915 -1;11747 -1;13415 -1;14231 -1;14291 -1;14478 -1;13913 -1;14993 -1;1\
    5092 -1;15392 -1;15445 -1;15629 -1;15690 -1;15791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03497 B10752.0;09001 B10752.96;10849 B10752.91;10915 B10752.113;11747 B10752.92;13415 B10752.8\
    5;14231 B10752.86;14291 B10752.87;14478 B10752.88;13913 B10752.9;14993 B10752.93;15092 B10752.\
    11;15392 B10752.110;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-75681) 33554432, degreeTerms% "03495 1;0350\
    5 -1;06938 -1;10849 -1;08220 -1;11747 -1;10847 -1;14231 -1;11746 -1;14478 -1;13185 -1;1499\
    3 -1;14589 -1;15392 -1;14989 -1;15629 -1;15389 -1;15791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03505 B10752.0;06938 B10752.89;08220 B10752.90;10847 B10752.82;11746 B10752.84;10849 B107\
      52.91;11747 B10752.92;14231 B10752.86;14478 B10752.88;13185 B10752.2;14589 B10752.111;14\
      989 B10752.6;15389 B10752.8;14993 B10752.93;15392 B10752.110;15629 B10752.14;15791 B1075\
      2.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-336833) 33554432, degreeTerms% "03495 1;03501 -\
    1;07002 -1;10915 -1;08220 -1;11747 -1;10913 -1;14291 -1;11746 -1;14478 -1;13340 -1;15092 -1;14\
    589 -1;15392 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03501 B10752.0;07002 B10752.94;08220 B10752.90;10913 B10752.83;11746 B10752.84;10915 B10752.11\
    3;11747 B10752.92;14291 B10752.87;14478 B10752.88;13340 B10752.3;14589 B10752.111;15089 B10752\
    .104;15389 B10752.8;15092 B10752.11;15392 B10752.110;15690 B10752.15;15791 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-753187) 8388608, degreeTerms% "03495 1;0349\
    8 -1;08998 -1;13415 -1;10847 -1;14231 -1;10913 -1;14291 -1;11746 -1;14478 -1;13909 -1;1544\
    5 -1;14989 -1;15629 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03498 B10752.0;08998 B10752.81;10847 B10752.82;10913 B10752.83;11746 B10752.84;13415 B107\
      52.85;14231 B10752.86;14291 B10752.87;14478 B10752.88;13909 B10752.5;14989 B10752.6;1508\
      9 B10752.104;15389 B10752.8;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752\
      .16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03495 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-442845) 67108864, degreeTerms% "03495 1;03496 \
    -1;12058 -1;13913 -1;13185 -1;14993 -1;13340 -1;15092 -1;14589 -1;15392 -1;13909 -1;15445 -1;1\
    4989 -1;15629 -1;15089 -1;15690 -1;15389 -1;15791 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03496 B10752.0;12058 B10752.1;13185 B10752.2;13340 B10752.3;14589 B10752.111;13909 B10752.5;14\
    989 B10752.6;15089 B10752.104;15389 B10752.8;13913 B10752.9;14993 B10752.93;15092 B10752.11;15\
    392 B10752.110;15445 B10752.13;15629 B10752.14;15690 B10752.15;15791 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1458083) 67108864, degreeTerms% "08995 1;0\
    9001 -1;17836 -1;19686 -1;19689 -1;21010 -1;22850 -1;26934 -1;26936 -1;30843 -1;23090 -1;2\
    7154 -1;27157 -1;31120 -1;30665 -1;36934 -1;36936 -1;37993 -1;32578 -1;32822 -1;32840 -1;3\
    3920 -1;38208 -1;38781 -1;38783 -1;39820 -1;38420 -1;39074 -1;39076 -1;39879 -1;39990 -1;4\
    0176 -1;40178 -1;40327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09001 B10752.17;17836 B10752.18;19686 B10752.19;19689 B10752.20;21010 B10752.21;22850 B10752.2\
    2;26934 B10752.23;26936 B10752.24;30843 B10752.25;23090 B10752.26;27154 B10752.27;27157 B10752\
    .28;31120 B10752.29;30665 B10752.30;36934 B10752.31;36936 B10752.32;37993 B10752.33;32578 B107\
    52.34;32822 B10752.35;32840 B10752.36;33920 B10752.37;38208 B10752.38;38781 B10752.39;38783 B1\
    0752.40;39820 B10752.41;38420 B10752.42;39074 B10752.43;39076 B10752.44;39879 B10752.45;39990 \
    B10752.46;40176 B10752.47;40178 B10752.48;40327 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2854745) 67108864, degreeTerms% "08995 1;0\
    9000 -1;18587 -1;19686 -1;20409 -1;21010 -1;26471 -1;26934 -1;28994 -1;30843 -1;26796 -1;2\
    7154 -1;30952 -1;31120 -1;36829 -1;36934 -1;37942 -1;37993 -1;28753 -1;32822 -1;29980 -1;3\
    3920 -1;37173 -1;38781 -1;37537 -1;39820 -1;38983 -1;39074 -1;39842 -1;39879 -1;40071 -1;4\
    0176 -1;40251 -1;40327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09000 B10752.17;18587 B10752.51;19686 B10752.19;20409 B10752.52;21010 B10752.21;26471 B10752.9\
    7;26934 B10752.23;28994 B10752.54;30843 B10752.25;26796 B10752.55;27154 B10752.27;30952 B10752\
    .56;31120 B10752.29;36829 B10752.98;36934 B10752.31;37942 B10752.58;37993 B10752.33;28753 B107\
    52.59;32822 B10752.35;29980 B10752.60;33920 B10752.37;37173 B10752.61;38781 B10752.39;37537 B1\
    0752.62;39820 B10752.41;38983 B10752.63;39074 B10752.43;39842 B10752.64;39879 B10752.45;40071 \
    B10752.65;40176 B10752.47;40251 B10752.66;40327 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-879149) 33554432, degreeTerms% "08995 1;08\
    999 -1;18605 -1;19689 -1;20409 -1;21010 -1;26475 -1;26936 -1;28994 -1;30843 -1;26800 -1;27\
    157 -1;30952 -1;31120 -1;36834 -1;36936 -1;37942 -1;37993 -1;28768 -1;32840 -1;29980 -1;33\
    920 -1;37191 -1;38783 -1;37537 -1;39820 -1;38985 -1;39076 -1;39842 -1;39879 -1;40073 -1;40\
    178 -1;40251 -1;40327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08999 B10752.17;18605 B10752.99;19689 B10752.20;20409 B10752.52;21010 B10752.21;26475 B10752.1\
    26;26936 B10752.24;28994 B10752.54;30843 B10752.25;26800 B10752.76;27157 B10752.28;30952 B1075\
    2.56;31120 B10752.29;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;28768 B1\
    0752.80;32840 B10752.36;29980 B10752.60;33920 B10752.37;37191 B10752.72;38783 B10752.40;37537 \
    B10752.62;39820 B10752.41;38985 B10752.78;39076 B10752.44;39842 B10752.64;39879 B10752.45;4007\
    3 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-318939) 33554432, degreeTerms% "08995 1;08\
    998 -1;22504 -1;22850 -1;26471 -1;26934 -1;26475 -1;26936 -1;28994 -1;30843 -1;30329 -1;30\
    665 -1;36829 -1;36934 -1;36834 -1;36936 -1;37942 -1;37993 -1;37027 -1;38208 -1;37173 -1;38\
    781 -1;37191 -1;38783 -1;37537 -1;39820 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;40\
    178 -1;40251 -1;40327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08998 B10752.17;22504 B10752.67;22850 B10752.22;26471 B10752.97;26934 B10752.23;26475 B10752.1\
    26;26936 B10752.24;28994 B10752.54;30843 B10752.25;30329 B10752.69;30665 B10752.30;36829 B1075\
    2.98;36934 B10752.31;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;37027 B1\
    0752.71;38208 B10752.38;37173 B10752.61;38781 B10752.39;37191 B10752.72;38783 B10752.40;37537 \
    B10752.62;39820 B10752.41;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;4007\
    3 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1372693) 67108864, degreeTerms% "08995 1;0\
    8997 -1;22590 -1;23090 -1;26796 -1;27154 -1;26800 -1;27157 -1;30952 -1;31120 -1;30329 -1;3\
    0665 -1;36829 -1;36934 -1;36834 -1;36936 -1;37942 -1;37993 -1;38369 -1;38420 -1;38983 -1;3\
    9074 -1;38985 -1;39076 -1;39842 -1;39879 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;4\
    0178 -1;40251 -1;40327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08997 B10752.17;22590 B10752.75;23090 B10752.26;26796 B10752.55;27154 B10752.27;26800 B10752.7\
    6;27157 B10752.28;30952 B10752.56;31120 B10752.29;30329 B10752.69;30665 B10752.30;36829 B10752\
    .98;36934 B10752.31;36834 B10752.127;36936 B10752.32;37942 B10752.58;37993 B10752.33;38369 B10\
    752.77;38420 B10752.42;38983 B10752.63;39074 B10752.43;38985 B10752.78;39076 B10752.44;39842 B\
    10752.64;39879 B10752.45;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;4007\
    3 B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10864
end
end

/- ENReplay.Batches.Degree.B0170 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08995 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-289545) 16777216, degreeTerms% "08995 1;08996 -\
    1;28128 -1;32578 -1;28753 -1;32822 -1;28768 -1;32840 -1;29980 -1;33920 -1;37027 -1;38208 -1;37\
    173 -1;38781 -1;37191 -1;38783 -1;37537 -1;39820 -1;38369 -1;38420 -1;38983 -1;39074 -1;38985 \
    -1;39076 -1;39842 -1;39879 -1;39929 -1;39990 -1;40071 -1;40176 -1;40073 -1;40178 -1;40251 -1;4\
    0327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "08996 B10752.17;28128 B10752.79;32578 B10752.34;28753 B10752.59;32822 B10752.35;28768 B10752.8\
    0;32840 B10752.36;29980 B10752.60;33920 B10752.37;37027 B10752.71;38208 B10752.38;37173 B10752\
    .61;38781 B10752.39;37191 B10752.72;38783 B10752.40;37537 B10752.62;39820 B10752.41;38369 B107\
    52.77;38420 B10752.42;38983 B10752.63;39074 B10752.43;38985 B10752.78;39076 B10752.44;39842 B1\
    0752.64;39879 B10752.45;39929 B10752.73;39990 B10752.46;40071 B10752.65;40176 B10752.47;40073 \
    B10752.74;40178 B10752.48;40251 B10752.66;40327 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-333329) 33554432, degreeTerms% "09002 1;09007 -\
    1;17837 -1;19698 -2;21011 -1;22867 -1;26947 -2;30845 -1;23100 -1;27160 -2;31123 -1;30686 -1;36\
    937 -2;37994 -1;32580 -1;32846 -2;33926 -1;38209 -1;38784 -2;39821 -1;38422 -1;39078 -2;39881 \
    -1;39991 -1;40179 -2;40328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09007 B10752.17;17837 B10752.18;19698 B10752.19;19698 B10752.20;21011 B10752.21;22867 B10752.2\
    2;26947 B10752.23;26947 B10752.24;30845 B10752.25;23100 B10752.26;27160 B10752.27;27160 B10752\
    .28;31123 B10752.29;30686 B10752.30;36937 B10752.31;36937 B10752.32;37994 B10752.33;32580 B107\
    52.34;32846 B10752.35;32846 B10752.36;33926 B10752.37;38209 B10752.38;38784 B10752.39;38784 B1\
    0752.40;39821 B10752.41;38422 B10752.42;39078 B10752.43;39078 B10752.44;39881 B10752.45;39991 \
    B10752.46;40179 B10752.47;40179 B10752.48;40328 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2712499) 67108864, degreeTerms% "09002 1;09\
    006 -1;18606 -1;19698 -1;20413 -1;21011 -1;26476 -1;26947 -1;29000 -1;30845 -1;26803 -1;27\
    160 -1;30955 -1;31123 -1;36836 -1;36937 -1;37945 -1;37994 -1;28769 -1;32846 -1;29982 -1;33\
    926 -1;37199 -1;38784 -1;37543 -1;39821 -1;38987 -1;39078 -1;39844 -1;39881 -1;40074 -1;40\
    179 -1;40252 -1;40328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09006 B10752.50;18606 B10752.51;19698 B10752.19;20413 B10752.52;21011 B10752.21;26476 B10752.5\
    3;26947 B10752.23;29000 B10752.54;30845 B10752.25;26803 B10752.55;27160 B10752.27;30955 B10752\
    .56;31123 B10752.29;36836 B10752.57;36937 B10752.31;37945 B10752.58;37994 B10752.33;28769 B107\
    52.59;32846 B10752.35;29982 B10752.60;33926 B10752.37;37199 B10752.61;38784 B10752.39;37543 B1\
    0752.62;39821 B10752.41;38987 B10752.63;39078 B10752.43;39844 B10752.64;39881 B10752.45;40074 \
    B10752.65;40179 B10752.47;40252 B10752.66;40328 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2712499) 67108864, degreeTerms% "09002 1;09\
    006 -1;18606 -1;19698 -1;20413 -1;21011 -1;26476 -1;26947 -1;29000 -1;30845 -1;26803 -1;27\
    160 -1;30955 -1;31123 -1;36836 -1;36937 -1;37945 -1;37994 -1;28769 -1;32846 -1;29982 -1;33\
    926 -1;37199 -1;38784 -1;37543 -1;39821 -1;38987 -1;39078 -1;39844 -1;39881 -1;40074 -1;40\
    179 -1;40252 -1;40328 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (376033) 16777216, degreeTerms% "09002 1;0900\
    5 -1;22514 -1;22867 -1;26476 -2;26947 -2;29000 -1;30845 -1;30342 -1;30686 -1;36836 -2;3693\
    7 -2;37945 -1;37994 -1;37033 -1;38209 -1;37199 -2;38784 -2;37543 -1;39821 -1;39930 -1;3999\
    1 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09005 B10752.17;22514 B10752.67;22867 B10752.22;26476 B10752.53;26947 B10752.23;26476 B10752.6\
    8;26947 B10752.24;29000 B10752.54;30845 B10752.25;30342 B10752.69;30686 B10752.30;36836 B10752\
    .57;36937 B10752.31;36836 B10752.70;36937 B10752.32;37945 B10752.58;37994 B10752.33;37033 B107\
    52.71;38209 B10752.38;37199 B10752.61;38784 B10752.39;37199 B10752.72;38784 B10752.40;37543 B1\
    0752.62;39821 B10752.41;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 \
    B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (275091) 33554432, degreeTerms% "09002 1;0900\
    4 -1;22594 -1;23100 -1;26803 -2;27160 -2;30955 -1;31123 -1;30342 -1;30686 -1;36836 -2;3693\
    7 -2;37945 -1;37994 -1;38371 -1;38422 -1;38987 -2;39078 -2;39844 -1;39881 -1;39930 -1;3999\
    1 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09004 B10752.17;22594 B10752.75;23100 B10752.26;26803 B10752.55;27160 B10752.27;26803 B10752.7\
    6;27160 B10752.28;30955 B10752.56;31123 B10752.29;30342 B10752.69;30686 B10752.30;36836 B10752\
    .57;36937 B10752.31;36836 B10752.70;36937 B10752.32;37945 B10752.58;37994 B10752.33;38371 B107\
    52.77;38422 B10752.42;38987 B10752.63;39078 B10752.43;38987 B10752.78;39078 B10752.44;39844 B1\
    0752.64;39881 B10752.45;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 \
    B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09002 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (16931) 33554432, degreeTerms% "09002 1;0900\
    3 -1;28129 -1;32580 -1;28769 -2;32846 -2;29982 -1;33926 -1;37033 -1;38209 -1;37199 -2;3878\
    4 -2;37543 -1;39821 -1;38371 -1;38422 -1;38987 -2;39078 -2;39844 -1;39881 -1;39930 -1;3999\
    1 -1;40074 -2;40179 -2;40252 -1;40328 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09003 B10752.17;28129 B10752.79;32580 B10752.34;28769 B10752.59;32846 B10752.35;28769 B10752.8\
    0;32846 B10752.36;29982 B10752.60;33926 B10752.37;37033 B10752.71;38209 B10752.38;37199 B10752\
    .61;38784 B10752.39;37199 B10752.72;38784 B10752.40;37543 B10752.62;39821 B10752.41;38371 B107\
    52.77;38422 B10752.42;38987 B10752.63;39078 B10752.43;38987 B10752.78;39078 B10752.44;39844 B1\
    0752.64;39881 B10752.45;39930 B10752.73;39991 B10752.46;40074 B10752.65;40179 B10752.47;40074 \
    B10752.74;40179 B10752.48;40252 B10752.66;40328 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-10241) 67108864, degreeTerms% "09008 1;0901\
    3 -1;17839 -1;19699 -2;21012 -1;22870 -1;26948 -2;30846 -1;23103 -1;27161 -2;31124 -1;3069\
    1 -1;36938 -2;37995 -1;32556 -1;32783 -2;33883 -1;38212 -1;38757 -2;39807 -1;38425 -1;3908\
    2 -2;39883 -1;39992 -1;40180 -2;40329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09013 B10752.17;17839 B10752.18;19699 B10752.19;19699 B10752.20;21012 B10752.21;22870 B10752.2\
    2;26948 B10752.23;26948 B10752.24;30846 B10752.25;23103 B10752.26;27161 B10752.27;27161 B10752\
    .28;31124 B10752.29;30691 B10752.30;36938 B10752.31;36938 B10752.32;37995 B10752.33;32556 B107\
    52.34;32783 B10752.35;32783 B10752.36;33883 B10752.37;38212 B10752.38;38757 B10752.107;38757 B\
    10752.108;39807 B10752.109;38425 B10752.42;39082 B10752.43;39082 B10752.44;39883 B10752.45;399\
    92 B10752.46;40180 B10752.47;40180 B10752.48;40329 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (89327) 67108864, degreeTerms% "09008 1;0901\
    2 -1;18573 -1;19699 -1;20390 -1;21012 -1;26477 -1;26948 -1;28963 -1;30846 -1;26805 -1;2716\
    1 -1;30956 -1;31124 -1;36837 -1;36938 -1;37946 -1;37995 -1;28717 -1;32783 -1;29947 -1;3388\
    3 -1;37136 -1;38757 -1;37516 -1;39807 -1;38991 -1;39082 -1;39846 -1;39883 -1;40075 -1;4018\
    0 -1;40253 -1;40329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09012 B10752.50;18573 B10752.51;19699 B10752.19;20390 B10752.52;21012 B10752.21;26477 B10752.5\
    3;26948 B10752.23;28963 B10752.54;30846 B10752.25;26805 B10752.55;27161 B10752.27;30956 B10752\
    .56;31124 B10752.29;36837 B10752.57;36938 B10752.31;37946 B10752.58;37995 B10752.33;28717 B107\
    52.59;32783 B10752.35;29947 B10752.60;33883 B10752.37;37136 B10752.61;38757 B10752.107;37516 B\
    10752.62;39807 B10752.109;38991 B10752.63;39082 B10752.43;39846 B10752.64;39883 B10752.45;4007\
    5 B10752.65;40180 B10752.47;40253 B10752.66;40329 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (89327) 67108864, degreeTerms% "09008 1;0901\
    2 -1;18573 -1;19699 -1;20390 -1;21012 -1;26477 -1;26948 -1;28963 -1;30846 -1;26805 -1;2716\
    1 -1;30956 -1;31124 -1;36837 -1;36938 -1;37946 -1;37995 -1;28717 -1;32783 -1;29947 -1;3388\
    3 -1;37136 -1;38757 -1;37516 -1;39807 -1;38991 -1;39082 -1;39846 -1;39883 -1;40075 -1;4018\
    0 -1;40253 -1;40329 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-371135) 67108864, degreeTerms% "09008 1;09011 \
    -1;22516 -1;22870 -1;26477 -2;26948 -2;28963 -1;30846 -1;30347 -1;30691 -1;36837 -2;36938 -2;3\
    7946 -1;37995 -1;37013 -1;38212 -1;37136 -2;38757 -2;37516 -1;39807 -1;39931 -1;39992 -1;4007\
    5 -2;40180 -2;40253 -1;40329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09011 B10752.17;22516 B10752.67;22870 B10752.22;26477 B10752.53;26948 B10752.23;26477 B10752.6\
    8;26948 B10752.24;28963 B10752.54;30846 B10752.25;30347 B10752.69;30691 B10752.30;36837 B10752\
    .57;36938 B10752.31;36837 B10752.70;36938 B10752.32;37946 B10752.58;37995 B10752.33;37013 B107\
    52.71;38212 B10752.38;37136 B10752.61;38757 B10752.107;37136 B10752.72;38757 B10752.108;37516 \
    B10752.62;39807 B10752.109;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;400\
    75 B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-65833) 67108864, degreeTerms% "09008 1;09010 -\
    1;22597 -1;23103 -1;26805 -2;27161 -2;30956 -1;31124 -1;30347 -1;30691 -1;36837 -2;36938 -2;37\
    946 -1;37995 -1;38374 -1;38425 -1;38991 -2;39082 -2;39846 -1;39883 -1;39931 -1;39992 -1;40075 \
    -2;40180 -2;40253 -1;40329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09010 B10752.17;22597 B10752.75;23103 B10752.26;26805 B10752.55;27161 B10752.27;26805 B10752.7\
    6;27161 B10752.28;30956 B10752.56;31124 B10752.29;30347 B10752.69;30691 B10752.30;36837 B10752\
    .57;36938 B10752.31;36837 B10752.70;36938 B10752.32;37946 B10752.58;37995 B10752.33;38374 B107\
    52.77;38425 B10752.42;38991 B10752.63;39082 B10752.43;38991 B10752.78;39082 B10752.44;39846 B1\
    0752.64;39883 B10752.45;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;40075 \
    B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09008 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (185213) 33554432, degreeTerms% "09008 1;09009 -\
    1;28105 -1;32556 -1;28717 -2;32783 -2;29947 -1;33883 -1;37013 -1;38212 -1;37136 -2;38757 -2;37\
    516 -1;39807 -1;38374 -1;38425 -1;38991 -2;39082 -2;39846 -1;39883 -1;39931 -1;39992 -1;40075 \
    -2;40180 -2;40253 -1;40329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09009 B10752.17;28105 B10752.79;32556 B10752.34;28717 B10752.59;32783 B10752.35;28717 B10752.8\
    0;32783 B10752.36;29947 B10752.60;33883 B10752.37;37013 B10752.71;38212 B10752.38;37136 B10752\
    .61;38757 B10752.107;37136 B10752.72;38757 B10752.108;37516 B10752.62;39807 B10752.109;38374 B\
    10752.77;38425 B10752.42;38991 B10752.63;39082 B10752.43;38991 B10752.78;39082 B10752.44;3984\
    6 B10752.64;39883 B10752.45;39931 B10752.73;39992 B10752.46;40075 B10752.65;40180 B10752.47;40\
    075 B10752.74;40180 B10752.48;40253 B10752.66;40329 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2849565) 67108864, degreeTerms% "09014 1;0\
    9020 -1;17840 -1;19700 -1;19703 -1;21013 -1;22868 -1;26949 -1;26952 -1;30847 -1;23104 -1;2\
    7164 -1;27166 -1;31127 -1;30687 -1;36939 -1;36941 -1;37996 -1;32572 -1;32813 -1;32834 -1;3\
    3913 -1;38213 -1;38781 -1;38788 -1;39820 -1;38427 -1;39084 -1;39086 -1;39885 -1;39993 -1;4\
    0181 -1;40183 -1;40330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09020 B10752.17;17840 B10752.18;19700 B10752.19;19703 B10752.20;21013 B10752.21;22868 B10752.2\
    2;26949 B10752.23;26952 B10752.24;30847 B10752.25;23104 B10752.26;27164 B10752.27;27166 B10752\
    .28;31127 B10752.29;30687 B10752.30;36939 B10752.31;36941 B10752.32;37996 B10752.33;32572 B107\
    52.34;32813 B10752.35;32834 B10752.36;33913 B10752.37;38213 B10752.38;38781 B10752.107;38788 B\
    10752.40;39820 B10752.109;38427 B10752.42;39084 B10752.43;39086 B10752.44;39885 B10752.45;3999\
    3 B10752.46;40181 B10752.47;40183 B10752.48;40330 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2276443) 67108864, degreeTerms% "09014 1;0\
    9019 -1;18581 -1;19700 -1;20404 -1;21013 -1;26477 -1;26949 -1;28983 -1;30847 -1;26806 -1;2\
    7164 -1;30958 -1;31127 -1;36837 -1;36939 -1;37948 -1;37996 -1;28736 -1;32813 -1;29974 -1;3\
    3913 -1;37166 -1;38781 -1;37534 -1;39820 -1;38993 -1;39084 -1;39848 -1;39885 -1;40076 -1;4\
    0181 -1;40254 -1;40330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09019 B10752.17;18581 B10752.51;19700 B10752.19;20404 B10752.52;21013 B10752.21;26477 B10752.9\
    7;26949 B10752.23;28983 B10752.54;30847 B10752.25;26806 B10752.55;27164 B10752.27;30958 B10752\
    .56;31127 B10752.29;36837 B10752.98;36939 B10752.31;37948 B10752.58;37996 B10752.33;28736 B107\
    52.59;32813 B10752.35;29974 B10752.60;33913 B10752.37;37166 B10752.61;38781 B10752.107;37534 B\
    10752.62;39820 B10752.109;38993 B10752.63;39084 B10752.43;39848 B10752.64;39885 B10752.45;4007\
    6 B10752.65;40181 B10752.47;40254 B10752.66;40330 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-937623) 33554432, degreeTerms% "09014 1;09\
    018 -1;18607 -1;19703 -1;20404 -1;21013 -1;26479 -1;26952 -1;28983 -1;30847 -1;26810 -1;27\
    166 -1;30958 -1;31127 -1;36839 -1;36941 -1;37948 -1;37996 -1;28762 -1;32834 -1;29974 -1;33\
    913 -1;37187 -1;38788 -1;37534 -1;39820 -1;38995 -1;39086 -1;39848 -1;39885 -1;40078 -1;40\
    183 -1;40254 -1;40330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09018 B10752.17;18607 B10752.99;19703 B10752.20;20404 B10752.52;21013 B10752.21;26479 B10752.6\
    8;26952 B10752.24;28983 B10752.54;30847 B10752.25;26810 B10752.76;27166 B10752.28;30958 B10752\
    .56;31127 B10752.29;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;28762 B107\
    52.80;32834 B10752.36;29974 B10752.60;33913 B10752.37;37187 B10752.72;38788 B10752.40;37534 B1\
    0752.62;39820 B10752.109;38995 B10752.78;39086 B10752.44;39848 B10752.64;39885 B10752.45;4007\
    8 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-41883) 2097152, degreeTerms% "09014 1;0901\
    7 -1;22510 -1;22868 -1;26477 -1;26949 -1;26479 -1;26952 -1;28983 -1;30847 -1;30343 -1;3068\
    7 -1;36837 -1;36939 -1;36839 -1;36941 -1;37948 -1;37996 -1;37023 -1;38213 -1;37166 -1;3878\
    1 -1;37187 -1;38788 -1;37534 -1;39820 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;4018\
    3 -1;40254 -1;40330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09017 B10752.17;22510 B10752.128;22868 B10752.22;26477 B10752.97;26949 B10752.23;26479 B10752.\
    68;26952 B10752.24;28983 B10752.54;30847 B10752.25;30343 B10752.69;30687 B10752.30;36837 B1075\
    2.98;36939 B10752.31;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;37023 B10\
    752.129;38213 B10752.38;37166 B10752.61;38781 B10752.107;37187 B10752.72;38788 B10752.40;3753\
    4 B10752.62;39820 B10752.109;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;4\
    0078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-50537) 4194304, degreeTerms% "09014 1;0901\
    6 -1;22598 -1;23104 -1;26806 -1;27164 -1;26810 -1;27166 -1;30958 -1;31127 -1;30343 -1;3068\
    7 -1;36837 -1;36939 -1;36839 -1;36941 -1;37948 -1;37996 -1;38376 -1;38427 -1;38993 -1;3908\
    4 -1;38995 -1;39086 -1;39848 -1;39885 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;4018\
    3 -1;40254 -1;40330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09016 B10752.17;22598 B10752.75;23104 B10752.26;26806 B10752.55;27164 B10752.27;26810 B10752.7\
    6;27166 B10752.28;30958 B10752.56;31127 B10752.29;30343 B10752.69;30687 B10752.30;36837 B10752\
    .98;36939 B10752.31;36839 B10752.70;36941 B10752.32;37948 B10752.58;37996 B10752.33;38376 B107\
    52.77;38427 B10752.42;38993 B10752.63;39084 B10752.43;38995 B10752.78;39086 B10752.44;39848 B1\
    0752.64;39885 B10752.45;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;40078 \
    B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09014 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-645941) 16777216, degreeTerms% "09014 1;09015 -\
    1;28121 -1;32572 -1;28736 -1;32813 -1;28762 -1;32834 -1;29974 -1;33913 -1;37023 -1;38213 -1;37\
    166 -1;38781 -1;37187 -1;38788 -1;37534 -1;39820 -1;38376 -1;38427 -1;38993 -1;39084 -1;38995 \
    -1;39086 -1;39848 -1;39885 -1;39932 -1;39993 -1;40076 -1;40181 -1;40078 -1;40183 -1;40254 -1;4\
    0330 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09015 B10752.17;28121 B10752.79;32572 B10752.34;28736 B10752.59;32813 B10752.35;28762 B10752.8\
    0;32834 B10752.36;29974 B10752.60;33913 B10752.37;37023 B10752.129;38213 B10752.38;37166 B1075\
    2.61;38781 B10752.107;37187 B10752.72;38788 B10752.40;37534 B10752.62;39820 B10752.109;38376 B\
    10752.77;38427 B10752.42;38993 B10752.63;39084 B10752.43;38995 B10752.78;39086 B10752.44;3984\
    8 B10752.64;39885 B10752.45;39932 B10752.73;39993 B10752.46;40076 B10752.65;40181 B10752.47;40\
    078 B10752.74;40183 B10752.48;40254 B10752.66;40330 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-980199) 67108864, degreeTerms% "09021 1;09027 -\
    1;17841 -1;19701 -1;19704 -1;21014 -1;22871 -1;26951 -1;26953 -1;30848 -1;23101 -1;27162 -1;27\
    165 -1;31126 -1;30689 -1;36940 -1;36942 -1;37997 -1;32577 -1;32821 -1;32839 -1;33919 -1;38214 \
    -1;38787 -1;38789 -1;39823 -1;38426 -1;39083 -1;39085 -1;39884 -1;39994 -1;40182 -1;40184 -1;4\
    0331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09027 B10752.17;17841 B10752.18;19701 B10752.19;19704 B10752.20;21014 B10752.21;22871 B10752.2\
    2;26951 B10752.23;26953 B10752.24;30848 B10752.25;23101 B10752.26;27162 B10752.27;27165 B10752\
    .28;31126 B10752.29;30689 B10752.30;36940 B10752.31;36942 B10752.32;37997 B10752.33;32577 B107\
    52.34;32821 B10752.35;32839 B10752.36;33919 B10752.37;38214 B10752.38;38787 B10752.107;38789 B\
    10752.40;39823 B10752.109;38426 B10752.42;39083 B10752.43;39085 B10752.44;39884 B10752.45;3999\
    4 B10752.46;40182 B10752.47;40184 B10752.48;40331 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1773387) 67108864, degreeTerms% "09021 1;09\
    026 -1;18588 -1;19701 -1;20410 -1;21014 -1;26478 -1;26951 -1;28995 -1;30848 -1;26804 -1;27\
    162 -1;30957 -1;31126 -1;36838 -1;36940 -1;37949 -1;37997 -1;28751 -1;32821 -1;29979 -1;33\
    919 -1;37174 -1;38787 -1;37538 -1;39823 -1;38992 -1;39083 -1;39847 -1;39884 -1;40077 -1;40\
    182 -1;40255 -1;40331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09026 B10752.17;18588 B10752.51;19701 B10752.19;20410 B10752.52;21014 B10752.21;26478 B10752.9\
    7;26951 B10752.23;28995 B10752.54;30848 B10752.25;26804 B10752.55;27162 B10752.27;30957 B10752\
    .56;31126 B10752.29;36838 B10752.98;36940 B10752.31;37949 B10752.58;37997 B10752.33;28751 B107\
    52.59;32821 B10752.35;29979 B10752.60;33919 B10752.37;37174 B10752.61;38787 B10752.107;37538 B\
    10752.62;39823 B10752.109;38992 B10752.63;39083 B10752.43;39847 B10752.64;39884 B10752.45;4007\
    7 B10752.65;40182 B10752.47;40255 B10752.66;40331 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-508625) 33554432, degreeTerms% "09021 1;09025 -\
    1;18608 -1;19704 -1;20410 -1;21014 -1;26480 -1;26953 -1;28995 -1;30848 -1;26808 -1;27165 -1;30\
    957 -1;31126 -1;36840 -1;36942 -1;37949 -1;37997 -1;28766 -1;32839 -1;29979 -1;33919 -1;37192 \
    -1;38789 -1;37538 -1;39823 -1;38994 -1;39085 -1;39847 -1;39884 -1;40079 -1;40184 -1;40255 -1;4\
    0331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09025 B10752.17;18608 B10752.99;19704 B10752.20;20410 B10752.52;21014 B10752.21;26480 B10752.6\
    8;26953 B10752.24;28995 B10752.54;30848 B10752.25;26808 B10752.76;27165 B10752.28;30957 B10752\
    .56;31126 B10752.29;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;28766 B107\
    52.80;32839 B10752.36;29979 B10752.60;33919 B10752.37;37192 B10752.72;38789 B10752.40;37538 B1\
    0752.62;39823 B10752.109;38994 B10752.78;39085 B10752.44;39847 B10752.64;39884 B10752.45;4007\
    9 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-388125) 16777216, degreeTerms% "09021 1;09024 -\
    1;22517 -1;22871 -1;26478 -1;26951 -1;26480 -1;26953 -1;28995 -1;30848 -1;30345 -1;30689 -1;36\
    838 -1;36940 -1;36840 -1;36942 -1;37949 -1;37997 -1;37028 -1;38214 -1;37174 -1;38787 -1;37192 \
    -1;38789 -1;37538 -1;39823 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40184 -1;40255 -1;4\
    0331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09024 B10752.17;22517 B10752.67;22871 B10752.22;26478 B10752.97;26951 B10752.23;26480 B10752.6\
    8;26953 B10752.24;28995 B10752.54;30848 B10752.25;30345 B10752.69;30689 B10752.30;36838 B10752\
    .98;36940 B10752.31;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;37028 B107\
    52.71;38214 B10752.38;37174 B10752.61;38787 B10752.107;37192 B10752.72;38789 B10752.40;37538 B\
    10752.62;39823 B10752.109;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;4007\
    9 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-890111) 67108864, degreeTerms% "09021 1;09023 -\
    1;22595 -1;23101 -1;26804 -1;27162 -1;26808 -1;27165 -1;30957 -1;31126 -1;30345 -1;30689 -1;36\
    838 -1;36940 -1;36840 -1;36942 -1;37949 -1;37997 -1;38375 -1;38426 -1;38992 -1;39083 -1;38994 \
    -1;39085 -1;39847 -1;39884 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40184 -1;40255 -1;4\
    0331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09023 B10752.17;22595 B10752.75;23101 B10752.26;26804 B10752.55;27162 B10752.27;26808 B10752.7\
    6;27165 B10752.28;30957 B10752.56;31126 B10752.29;30345 B10752.69;30689 B10752.30;36838 B10752\
    .98;36940 B10752.31;36840 B10752.70;36942 B10752.32;37949 B10752.58;37997 B10752.33;38375 B107\
    52.77;38426 B10752.42;38992 B10752.63;39083 B10752.43;38994 B10752.78;39085 B10752.44;39847 B1\
    0752.64;39884 B10752.45;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;40079 \
    B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09021 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1033277) 67108864, degreeTerms% "09021 1;09\
    022 -1;28126 -1;32577 -1;28751 -1;32821 -1;28766 -1;32839 -1;29979 -1;33919 -1;37028 -1;38\
    214 -1;37174 -1;38787 -1;37192 -1;38789 -1;37538 -1;39823 -1;38375 -1;38426 -1;38992 -1;39\
    083 -1;38994 -1;39085 -1;39847 -1;39884 -1;39933 -1;39994 -1;40077 -1;40182 -1;40079 -1;40\
    184 -1;40255 -1;40331 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09022 B10752.17;28126 B10752.79;32577 B10752.34;28751 B10752.59;32821 B10752.35;28766 B10752.8\
    0;32839 B10752.36;29979 B10752.60;33919 B10752.37;37028 B10752.71;38214 B10752.38;37174 B10752\
    .61;38787 B10752.107;37192 B10752.72;38789 B10752.40;37538 B10752.62;39823 B10752.109;38375 B1\
    0752.77;38426 B10752.42;38992 B10752.63;39083 B10752.43;38994 B10752.78;39085 B10752.44;39847 \
    B10752.64;39884 B10752.45;39933 B10752.73;39994 B10752.46;40077 B10752.65;40182 B10752.47;4007\
    9 B10752.74;40184 B10752.48;40255 B10752.66;40331 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-206605) 33554432, degreeTerms% "03277 1;03279 -\
    1;09033 -1;10730 -2;11609 -1;13392 -1;14054 -2;14401 -1;14030 -1;14884 -2;15262 -1;15424 -1;15\
    511 -2;15701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03279 B10752.0;09033 B10752.96;10730 B10752.106;10730 B10752.95;11609 B10752.92;13392 B10752.1\
    02;14054 B10752.86;14054 B10752.87;14401 B10752.130;14030 B10752.9;14884 B10752.10;14884 B1075\
    2.11;15262 B10752.12;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-306165) 67108864, degreeTerms% "03277 1;03283 \
    -1;06814 -1;10730 -1;08139 -1;11609 -1;10729 -1;14054 -1;11608 -1;14401 -1;13191 -1;14884 -1;1\
    4540 -1;15262 -1;14881 -1;15511 -1;15261 -1;15701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03283 B10752.125;06814 B10752.89;08139 B10752.90;10729 B10752.100;11608 B10752.131;10730 B1075\
    2.106;11609 B10752.92;14054 B10752.86;14401 B10752.130;13191 B10752.2;14540 B10752.4;14881 B10\
    752.103;15261 B10752.8;14884 B10752.10;15262 B10752.12;15511 B10752.14;15701 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-306165) 67108864, degreeTerms% "03277 1;03283 \
    -1;06814 -1;10730 -1;08139 -1;11609 -1;10729 -1;14054 -1;11608 -1;14401 -1;13191 -1;14884 -1;1\
    4540 -1;15262 -1;14881 -1;15511 -1;15261 -1;15701 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2505695) 67108864, degreeTerms% "03277 1;0\
    3280 -1;09031 -1;13392 -1;10729 -2;14054 -2;11608 -1;14401 -1;14027 -1;15424 -1;14881 -2;1\
    5511 -2;15261 -1;15701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03280 B10752.0;09031 B10752.81;10729 B10752.100;10729 B10752.101;11608 B10752.131;13392 B10752\
    .102;14054 B10752.86;14054 B10752.87;14401 B10752.130;14027 B10752.5;14881 B10752.103;14881 B1\
    0752.104;15261 B10752.8;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03277 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (20831) 33554432, degreeTerms% "03277 1;0327\
    8 -1;12086 -1;14030 -1;13191 -2;14884 -2;14540 -1;15262 -1;14027 -1;15424 -1;14881 -2;1551\
    1 -2;15261 -1;15701 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03278 B10752.0;12086 B10752.1;13191 B10752.2;13191 B10752.3;14540 B10752.4;14027 B10752.5;1488\
    1 B10752.103;14881 B10752.104;15261 B10752.8;14030 B10752.9;14884 B10752.10;14884 B10752.11;15\
    262 B10752.12;15424 B10752.105;15511 B10752.14;15511 B10752.15;15701 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-89257) 33554432, degreeTerms% "09028 1;09033 -\
    1;17842 -1;19705 -2;21015 -1;22881 -1;26955 -2;30850 -1;23114 -1;27168 -2;31129 -1;30709 -1;36\
    943 -2;37998 -1;32552 -1;32774 -2;33877 -1;38224 -1;38747 -2;39801 -1;38437 -1;39108 -2;39886 \
    -1;39995 -1;40185 -2;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09033 B10752.17;17842 B10752.18;19705 B10752.19;19705 B10752.20;21015 B10752.21;22881 B10752.2\
    2;26955 B10752.23;26955 B10752.24;30850 B10752.25;23114 B10752.26;27168 B10752.27;27168 B10752\
    .28;31129 B10752.29;30709 B10752.30;36943 B10752.31;36943 B10752.32;37998 B10752.33;32552 B107\
    52.34;32774 B10752.35;32774 B10752.36;33877 B10752.37;38224 B10752.38;38747 B10752.107;38747 B\
    10752.108;39801 B10752.109;38437 B10752.42;39108 B10752.43;39108 B10752.44;39886 B10752.45;399\
    95 B10752.46;40185 B10752.47;40185 B10752.48;40332 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (44255) 67108864, degreeTerms% "09028 1;0903\
    2 -1;18567 -1;19705 -1;20385 -1;21015 -1;26481 -1;26955 -1;28957 -1;30850 -1;26818 -1;2716\
    8 -1;30960 -1;31129 -1;36842 -1;36943 -1;37952 -1;37998 -1;28709 -1;32774 -1;29942 -1;3387\
    7 -1;37127 -1;38747 -1;37511 -1;39801 -1;39017 -1;39108 -1;39849 -1;39886 -1;40080 -1;4018\
    5 -1;40256 -1;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09032 B10752.50;18567 B10752.51;19705 B10752.19;20385 B10752.52;21015 B10752.21;26481 B10752.5\
    3;26955 B10752.23;28957 B10752.54;30850 B10752.25;26818 B10752.55;27168 B10752.27;30960 B10752\
    .56;31129 B10752.29;36842 B10752.57;36943 B10752.31;37952 B10752.58;37998 B10752.33;28709 B107\
    52.59;32774 B10752.35;29942 B10752.60;33877 B10752.37;37127 B10752.61;38747 B10752.107;37511 B\
    10752.62;39801 B10752.109;39017 B10752.63;39108 B10752.43;39849 B10752.64;39886 B10752.45;4008\
    0 B10752.65;40185 B10752.47;40256 B10752.66;40332 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (44255) 67108864, degreeTerms% "09028 1;0903\
    2 -1;18567 -1;19705 -1;20385 -1;21015 -1;26481 -1;26955 -1;28957 -1;30850 -1;26818 -1;2716\
    8 -1;30960 -1;31129 -1;36842 -1;36943 -1;37952 -1;37998 -1;28709 -1;32774 -1;29942 -1;3387\
    7 -1;37127 -1;38747 -1;37511 -1;39801 -1;39017 -1;39108 -1;39849 -1;39886 -1;40080 -1;4018\
    5 -1;40256 -1;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09032 B10752.50;18567 B10752.51;19705 B10752.19;20385 B10752.52;21015 B10752.21;26481 B10752.5\
    3;26955 B10752.23;28957 B10752.54;30850 B10752.25;26818 B10752.55;27168 B10752.27;30960 B10752\
    .56;31129 B10752.29;36842 B10752.57;36943 B10752.31;37952 B10752.58;37998 B10752.33;28709 B107\
    52.59;32774 B10752.35;29942 B10752.60;33877 B10752.37;37127 B10752.61;38747 B10752.107;37511 B\
    10752.62;39801 B10752.109;39017 B10752.63;39108 B10752.43;39849 B10752.64;39886 B10752.45;4008\
    0 B10752.65;40185 B10752.47;40256 B10752.66;40332 B10752.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-141) 32768, degreeTerms% "09028 1;09031 -1;\
    22518 -1;22881 -1;26481 -2;26955 -2;28957 -1;30850 -1;30365 -1;30709 -1;36842 -2;36943 -2;\
    37952 -1;37998 -1;37009 -1;38224 -1;37127 -2;38747 -2;37511 -1;39801 -1;39934 -1;39995 -1;\
    40080 -2;40185 -2;40256 -1;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09031 B10752.17;22518 B10752.67;22881 B10752.22;26481 B10752.53;26955 B10752.23;26481 B10752.6\
    8;26955 B10752.24;28957 B10752.54;30850 B10752.25;30365 B10752.69;30709 B10752.30;36842 B10752\
    .57;36943 B10752.31;36842 B10752.70;36943 B10752.32;37952 B10752.58;37998 B10752.33;37009 B107\
    52.71;38224 B10752.38;37127 B10752.61;38747 B10752.107;37127 B10752.72;38747 B10752.108;37511 \
    B10752.62;39801 B10752.109;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;400\
    80 B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (69627) 16777216, degreeTerms% "09028 1;0903\
    0 -1;22608 -1;23114 -1;26818 -2;27168 -2;30960 -1;31129 -1;30365 -1;30709 -1;36842 -2;3694\
    3 -2;37952 -1;37998 -1;38386 -1;38437 -1;39017 -2;39108 -2;39849 -1;39886 -1;39934 -1;3999\
    5 -1;40080 -2;40185 -2;40256 -1;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09030 B10752.17;22608 B10752.75;23114 B10752.26;26818 B10752.55;27168 B10752.27;26818 B10752.7\
    6;27168 B10752.28;30960 B10752.56;31129 B10752.29;30365 B10752.69;30709 B10752.30;36842 B10752\
    .57;36943 B10752.31;36842 B10752.70;36943 B10752.32;37952 B10752.58;37998 B10752.33;38386 B107\
    52.77;38437 B10752.42;39017 B10752.63;39108 B10752.43;39017 B10752.78;39108 B10752.44;39849 B1\
    0752.64;39886 B10752.45;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;40080 \
    B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09028 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111127) 8388608, degreeTerms% "09028 1;0902\
    9 -1;28101 -1;32552 -1;28709 -2;32774 -2;29942 -1;33877 -1;37009 -1;38224 -1;37127 -2;3874\
    7 -2;37511 -1;39801 -1;38386 -1;38437 -1;39017 -2;39108 -2;39849 -1;39886 -1;39934 -1;3999\
    5 -1;40080 -2;40185 -2;40256 -1;40332 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09029 B10752.17;28101 B10752.79;32552 B10752.34;28709 B10752.59;32774 B10752.35;28709 B10752.8\
    0;32774 B10752.36;29942 B10752.60;33877 B10752.37;37009 B10752.71;38224 B10752.38;37127 B10752\
    .61;38747 B10752.107;37127 B10752.72;38747 B10752.108;37511 B10752.62;39801 B10752.109;38386 B\
    10752.77;38437 B10752.42;39017 B10752.63;39108 B10752.43;39017 B10752.78;39108 B10752.44;3984\
    9 B10752.64;39886 B10752.45;39934 B10752.73;39995 B10752.46;40080 B10752.65;40185 B10752.47;40\
    080 B10752.74;40185 B10752.48;40256 B10752.66;40332 B10752.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-66773) 4194304, degreeTerms% "03289 1;03291 -1;\
    09040 -1;10742 -1;10770 -1;11621 -1;13397 -1;14060 -1;14079 -1;14405 -1;14037 -1;14910 -1;1493\
    1 -1;15274 -1;15429 -1;15522 -1;15535 -1;15711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03291 B10752.0;09040 B10752.96;10742 B10752.106;10770 B10752.95;11621 B10752.92;13397 B10752.1\
    02;14060 B10752.86;14079 B10752.87;14405 B10752.130;14037 B10752.9;14910 B10752.10;14931 B1075\
    2.11;15274 B10752.12;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-755323) 67108864, degreeTerms% "03289 1;03303 -\
    1;06820 -1;10742 -1;08143 -1;11621 -1;10735 -1;14060 -1;11613 -1;14405 -1;13197 -1;14910 -1;14\
    543 -1;15274 -1;14888 -1;15522 -1;15265 -1;15711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03303 B10752.0;06820 B10752.89;08143 B10752.90;10735 B10752.100;11613 B10752.131;10742 B10752.\
    106;11621 B10752.92;14060 B10752.86;14405 B10752.130;13197 B10752.2;14543 B10752.4;14888 B1075\
    2.103;15265 B10752.8;14910 B10752.10;15274 B10752.12;15522 B10752.14;15711 B10752.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-357229) 67108864, degreeTerms% "03289 1;03298 -\
    1;06839 -1;10770 -1;08143 -1;11621 -1;10762 -1;14079 -1;11613 -1;14405 -1;13222 -1;14931 -1;14\
    543 -1;15274 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03298 B10752.0;06839 B10752.94;08143 B10752.90;10762 B10752.101;11613 B10752.131;10770 B10752.\
    95;11621 B10752.92;14079 B10752.87;14405 B10752.130;13222 B10752.3;14543 B10752.4;14914 B10752\
    .104;15265 B10752.8;14931 B10752.11;15274 B10752.12;15535 B10752.15;15711 B10752.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-73697) 16777216, degreeTerms% "03289 1;0329\
    4 -1;08938 -1;13397 -1;10735 -1;14060 -1;10762 -1;14079 -1;11613 -1;14405 -1;13876 -1;1542\
    9 -1;14888 -1;15522 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03294 B10752.0;08938 B10752.81;10735 B10752.100;10762 B10752.101;11613 B10752.131;13397 B10752\
    .102;14060 B10752.86;14079 B10752.87;14405 B10752.130;13876 B10752.5;14888 B10752.103;14914 B1\
    0752.104;15265 B10752.8;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03289 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-100887) 16777216, degreeTerms% "03289 1;03290 -\
    1;12091 -1;14037 -1;13197 -1;14910 -1;13222 -1;14931 -1;14543 -1;15274 -1;13876 -1;15429 -1;14\
    888 -1;15522 -1;14914 -1;15535 -1;15265 -1;15711 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03290 B10752.0;12091 B10752.1;13197 B10752.2;13222 B10752.3;14543 B10752.4;13876 B10752.5;1488\
    8 B10752.103;14914 B10752.104;15265 B10752.8;14037 B10752.9;14910 B10752.10;14931 B10752.11;15\
    274 B10752.12;15429 B10752.105;15522 B10752.14;15535 B10752.15;15711 B10752.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-469623) 33554432, degreeTerms% "09034 1;09040 -\
    1;17843 -1;19706 -1;19709 -1;21016 -1;22875 -1;26956 -1;26959 -1;30851 -1;23115 -1;27171 -1;27\
    173 -1;31132 -1;30698 -1;36945 -1;36947 -1;38000 -1;32554 -1;32777 -1;32780 -1;33880 -1;38225 \
    -1;38750 -1;38753 -1;39803 -1;38439 -1;39110 -1;39112 -1;39887 -1;39996 -1;40186 -1;40188 -1;4\
    0333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09040 B10752.17;17843 B10752.18;19706 B10752.19;19709 B10752.20;21016 B10752.21;22875 B10752.2\
    2;26956 B10752.23;26959 B10752.24;30851 B10752.25;23115 B10752.26;27171 B10752.27;27173 B10752\
    .28;31132 B10752.29;30698 B10752.30;36945 B10752.31;36947 B10752.32;38000 B10752.33;32554 B107\
    52.34;32777 B10752.35;32780 B10752.36;33880 B10752.37;38225 B10752.38;38750 B10752.107;38753 B\
    10752.108;39803 B10752.109;38439 B10752.42;39110 B10752.43;39112 B10752.44;39887 B10752.132;39\
    996 B10752.46;40186 B10752.47;40188 B10752.48;40333 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-141717) 33554432, degreeTerms% "09034 1;09\
    039 -1;18568 -1;19706 -1;20387 -1;21016 -1;26482 -1;26956 -1;28959 -1;30851 -1;26819 -1;27\
    171 -1;30962 -1;31132 -1;36844 -1;36945 -1;37954 -1;38000 -1;28711 -1;32777 -1;29945 -1;33\
    880 -1;37130 -1;38750 -1;37513 -1;39803 -1;39019 -1;39110 -1;39850 -1;39887 -1;40081 -1;40\
    186 -1;40257 -1;40333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09039 B10752.17;18568 B10752.51;19706 B10752.19;20387 B10752.52;21016 B10752.21;26482 B10752.5\
    3;26956 B10752.23;28959 B10752.54;30851 B10752.25;26819 B10752.55;27171 B10752.27;30962 B10752\
    .56;31132 B10752.29;36844 B10752.57;36945 B10752.31;37954 B10752.58;38000 B10752.33;28711 B107\
    52.59;32777 B10752.35;29945 B10752.60;33880 B10752.37;37130 B10752.61;38750 B10752.107;37513 B\
    10752.62;39803 B10752.109;39019 B10752.63;39110 B10752.43;39850 B10752.133;39887 B10752.132;40\
    081 B10752.65;40186 B10752.47;40257 B10752.66;40333 B10752.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-284745) 33554432, degreeTerms% "09034 1;09\
    038 -1;18574 -1;19709 -1;20387 -1;21016 -1;26485 -1;26959 -1;28959 -1;30851 -1;26823 -1;27\
    173 -1;30962 -1;31132 -1;36846 -1;36947 -1;37954 -1;38000 -1;28715 -1;32780 -1;29945 -1;33\
    880 -1;37133 -1;38753 -1;37513 -1;39803 -1;39021 -1;39112 -1;39850 -1;39887 -1;40083 -1;40\
    188 -1;40257 -1;40333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09038 B10752.17;18574 B10752.99;19709 B10752.20;20387 B10752.52;21016 B10752.21;26485 B10752.6\
    8;26959 B10752.24;28959 B10752.54;30851 B10752.25;26823 B10752.76;27173 B10752.28;30962 B10752\
    .56;31132 B10752.29;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;28715 B107\
    52.80;32780 B10752.36;29945 B10752.60;33880 B10752.37;37133 B10752.72;38753 B10752.108;37513 B\
    10752.62;39803 B10752.109;39021 B10752.78;39112 B10752.44;39850 B10752.133;39887 B10752.132;40\
    083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-322203) 33554432, degreeTerms% "09034 1;09\
    037 -1;22511 -1;22875 -1;26482 -1;26956 -1;26485 -1;26959 -1;28959 -1;30851 -1;30354 -1;30\
    698 -1;36844 -1;36945 -1;36846 -1;36947 -1;37954 -1;38000 -1;37010 -1;38225 -1;37130 -1;38\
    750 -1;37133 -1;38753 -1;37513 -1;39803 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40\
    188 -1;40257 -1;40333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09037 B10752.17;22511 B10752.128;22875 B10752.22;26482 B10752.53;26956 B10752.23;26485 B10752.\
    68;26959 B10752.24;28959 B10752.54;30851 B10752.25;30354 B10752.69;30698 B10752.30;36844 B1075\
    2.57;36945 B10752.31;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;37010 B10\
    752.129;38225 B10752.38;37130 B10752.61;38750 B10752.107;37133 B10752.72;38753 B10752.108;3751\
    3 B10752.62;39803 B10752.109;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;4\
    0083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-536955) 67108864, degreeTerms% "09034 1;09\
    036 -1;22609 -1;23115 -1;26819 -1;27171 -1;26823 -1;27173 -1;30962 -1;31132 -1;30354 -1;30\
    698 -1;36844 -1;36945 -1;36846 -1;36947 -1;37954 -1;38000 -1;38388 -1;38439 -1;39019 -1;39\
    110 -1;39021 -1;39112 -1;39850 -1;39887 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40\
    188 -1;40257 -1;40333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09036 B10752.17;22609 B10752.75;23115 B10752.26;26819 B10752.55;27171 B10752.27;26823 B10752.7\
    6;27173 B10752.28;30962 B10752.56;31132 B10752.29;30354 B10752.69;30698 B10752.30;36844 B10752\
    .57;36945 B10752.31;36846 B10752.70;36947 B10752.32;37954 B10752.58;38000 B10752.33;38388 B107\
    52.77;38439 B10752.42;39019 B10752.63;39110 B10752.43;39021 B10752.78;39112 B10752.44;39850 B1\
    0752.133;39887 B10752.132;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;4008\
    3 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09034 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-718825) 33554432, degreeTerms% "09034 1;09\
    035 -1;28103 -1;32554 -1;28711 -1;32777 -1;28715 -1;32780 -1;29945 -1;33880 -1;37010 -1;38\
    225 -1;37130 -1;38750 -1;37133 -1;38753 -1;37513 -1;39803 -1;38388 -1;38439 -1;39019 -1;39\
    110 -1;39021 -1;39112 -1;39850 -1;39887 -1;39935 -1;39996 -1;40081 -1;40186 -1;40083 -1;40\
    188 -1;40257 -1;40333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09035 B10752.17;28103 B10752.79;32554 B10752.34;28711 B10752.59;32777 B10752.35;28715 B10752.8\
    0;32780 B10752.36;29945 B10752.60;33880 B10752.37;37010 B10752.129;38225 B10752.38;37130 B1075\
    2.61;38750 B10752.107;37133 B10752.72;38753 B10752.108;37513 B10752.62;39803 B10752.109;38388 \
    B10752.77;38439 B10752.42;39019 B10752.63;39110 B10752.43;39021 B10752.78;39112 B10752.44;3985\
    0 B10752.133;39887 B10752.132;39935 B10752.73;39996 B10752.46;40081 B10752.65;40186 B10752.47;\
    40083 B10752.74;40188 B10752.48;40257 B10752.66;40333 B10752.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-690295) 33554432, degreeTerms% "03310 1;03312 \
    -1;09047 -1;10756 -1;10777 -1;11627 -1;13404 -1;14073 -1;14086 -1;14411 -1;13991 -1;14903 -1;1\
    4924 -1;15275 -1;15436 -1;15529 -1;15542 -1;15718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03312 B10752.0;09047 B10752.96;10756 B10752.106;10777 B10752.95;11627 B10752.92;13404 B10752.1\
    02;14073 B10752.86;14086 B10752.87;14411 B10752.130;13991 B10752.9;14903 B10752.10;14924 B1075\
    2.11;15275 B10752.110;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-19761) 4194304, degreeTerms% "03310 1;03320 -1;\
    06827 -1;10756 -1;08150 -1;11627 -1;10755 -1;14073 -1;11626 -1;14411 -1;13147 -1;14903 -1;1454\
    4 -1;15275 -1;14900 -1;15529 -1;15272 -1;15718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03320 B10752.0;06827 B10752.89;08150 B10752.90;10755 B10752.100;11626 B10752.131;10756 B10752.\
    106;11627 B10752.92;14073 B10752.86;14411 B10752.130;13147 B10752.2;14544 B10752.111;14900 B10\
    752.103;15272 B10752.8;14903 B10752.10;15275 B10752.110;15529 B10752.14;15718 B10752.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (84593) 8388608, degreeTerms% "03310 1;03316 -1;0\
    6846 -1;10777 -1;08150 -1;11627 -1;10776 -1;14086 -1;11626 -1;14411 -1;13210 -1;14924 -1;1454\
    4 -1;15275 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03316 B10752.0;06846 B10752.94;08150 B10752.90;10776 B10752.101;11626 B10752.131;10777 B10752.\
    95;11627 B10752.92;14086 B10752.87;14411 B10752.130;13210 B10752.3;14544 B10752.111;14921 B107\
    52.104;15272 B10752.8;14924 B10752.11;15275 B10752.110;15542 B10752.15;15718 B10752.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4282155) 67108864, degreeTerms% "03310 1;03313 \
    -1;09044 -1;13404 -1;10755 -1;14073 -1;10776 -1;14086 -1;11626 -1;14411 -1;13987 -1;15436 -1;1\
    4900 -1;15529 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03313 B10752.0;09044 B10752.81;10755 B10752.100;10776 B10752.101;11626 B10752.131;13404 B10752\
    .102;14073 B10752.86;14086 B10752.87;14411 B10752.130;13987 B10752.5;14900 B10752.103;14921 B1\
    0752.104;15272 B10752.8;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03310 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (73709) 16777216, degreeTerms% "03310 1;03311 -1;\
    12038 -1;13991 -1;13147 -1;14903 -1;13210 -1;14924 -1;14544 -1;15275 -1;13987 -1;15436 -1;1490\
    0 -1;15529 -1;14921 -1;15542 -1;15272 -1;15718 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03311 B10752.0;12038 B10752.1;13147 B10752.2;13210 B10752.3;14544 B10752.111;13987 B10752.5;14\
    900 B10752.103;14921 B10752.104;15272 B10752.8;13991 B10752.9;14903 B10752.10;14924 B10752.11;\
    15275 B10752.110;15436 B10752.105;15529 B10752.14;15542 B10752.15;15718 B10752.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-681509) 67108864, degreeTerms% "09041 1;09047 -\
    1;17844 -1;19707 -1;19710 -1;21017 -1;22882 -1;26958 -1;26960 -1;30852 -1;23108 -1;27169 -1;27\
    172 -1;31131 -1;30706 -1;36946 -1;36948 -1;38001 -1;32555 -1;32778 -1;32781 -1;33881 -1;38226 \
    -1;38751 -1;38754 -1;39804 -1;38438 -1;39109 -1;39111 -1;39887 -1;39997 -1;40187 -1;40189 -1;4\
    0334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09047 B10752.17;17844 B10752.18;19707 B10752.19;19710 B10752.20;21017 B10752.21;22882 B10752.2\
    2;26958 B10752.23;26960 B10752.24;30852 B10752.25;23108 B10752.26;27169 B10752.27;27172 B10752\
    .28;31131 B10752.29;30706 B10752.30;36946 B10752.31;36948 B10752.32;38001 B10752.33;32555 B107\
    52.34;32778 B10752.35;32781 B10752.36;33881 B10752.37;38226 B10752.38;38751 B10752.107;38754 B\
    10752.108;39804 B10752.109;38438 B10752.42;39109 B10752.43;39111 B10752.44;39887 B10752.45;399\
    97 B10752.46;40187 B10752.47;40189 B10752.48;40334 B10752.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-49221) 67108864, degreeTerms% "09041 1;0904\
    6 -1;18569 -1;19707 -1;20388 -1;21017 -1;26484 -1;26958 -1;28961 -1;30852 -1;26812 -1;2716\
    9 -1;30961 -1;31131 -1;36845 -1;36946 -1;37955 -1;38001 -1;28713 -1;32778 -1;29946 -1;3388\
    1 -1;37131 -1;38751 -1;37514 -1;39804 -1;39018 -1;39109 -1;39850 -1;39887 -1;40082 -1;4018\
    7 -1;40258 -1;40334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09046 B10752.17;18569 B10752.51;19707 B10752.19;20388 B10752.52;21017 B10752.21;26484 B10752.5\
    3;26958 B10752.23;28961 B10752.54;30852 B10752.25;26812 B10752.55;27169 B10752.27;30961 B10752\
    .56;31131 B10752.29;36845 B10752.57;36946 B10752.31;37955 B10752.58;38001 B10752.33;28713 B107\
    52.59;32778 B10752.35;29946 B10752.60;33881 B10752.37;37131 B10752.61;38751 B10752.107;37514 B\
    10752.62;39804 B10752.109;39018 B10752.63;39109 B10752.43;39850 B10752.64;39887 B10752.45;4008\
    2 B10752.65;40187 B10752.47;40258 B10752.66;40334 B10752.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2877) 67108864, degreeTerms% "09041 1;09045 \
    -1;18575 -1;19710 -1;20388 -1;21017 -1;26486 -1;26960 -1;28961 -1;30852 -1;26821 -1;27172 \
    -1;30961 -1;31131 -1;36847 -1;36948 -1;37955 -1;38001 -1;28716 -1;32781 -1;29946 -1;33881 \
    -1;37134 -1;38754 -1;37514 -1;39804 -1;39020 -1;39111 -1;39850 -1;39887 -1;40084 -1;40189 \
    -1;40258 -1;40334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09045 B10752.17;18575 B10752.99;19710 B10752.20;20388 B10752.52;21017 B10752.21;26486 B10752.6\
    8;26960 B10752.24;28961 B10752.54;30852 B10752.25;26821 B10752.76;27172 B10752.28;30961 B10752\
    .56;31131 B10752.29;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;28716 B107\
    52.80;32781 B10752.36;29946 B10752.60;33881 B10752.37;37134 B10752.72;38754 B10752.108;37514 B\
    10752.62;39804 B10752.109;39020 B10752.78;39111 B10752.44;39850 B10752.64;39887 B10752.45;4008\
    4 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-453143) 67108864, degreeTerms% "09041 1;09044 -\
    1;22519 -1;22882 -1;26484 -1;26958 -1;26486 -1;26960 -1;28961 -1;30852 -1;30362 -1;30706 -1;36\
    845 -1;36946 -1;36847 -1;36948 -1;37955 -1;38001 -1;37011 -1;38226 -1;37131 -1;38751 -1;37134 \
    -1;38754 -1;37514 -1;39804 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;40189 -1;40258 -1;4\
    0334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09044 B10752.17;22519 B10752.67;22882 B10752.22;26484 B10752.53;26958 B10752.23;26486 B10752.6\
    8;26960 B10752.24;28961 B10752.54;30852 B10752.25;30362 B10752.69;30706 B10752.30;36845 B10752\
    .57;36946 B10752.31;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;37011 B107\
    52.71;38226 B10752.38;37131 B10752.61;38751 B10752.107;37134 B10752.72;38754 B10752.108;37514 \
    B10752.62;39804 B10752.109;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;400\
    84 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (84615) 67108864, degreeTerms% "09041 1;0904\
    3 -1;22602 -1;23108 -1;26812 -1;27169 -1;26821 -1;27172 -1;30961 -1;31131 -1;30362 -1;3070\
    6 -1;36845 -1;36946 -1;36847 -1;36948 -1;37955 -1;38001 -1;38387 -1;38438 -1;39018 -1;3910\
    9 -1;39020 -1;39111 -1;39850 -1;39887 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;4018\
    9 -1;40258 -1;40334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09043 B10752.17;22602 B10752.75;23108 B10752.26;26812 B10752.55;27169 B10752.27;26821 B10752.7\
    6;27172 B10752.28;30961 B10752.56;31131 B10752.29;30362 B10752.69;30706 B10752.30;36845 B10752\
    .57;36946 B10752.31;36847 B10752.70;36948 B10752.32;37955 B10752.58;38001 B10752.33;38387 B107\
    52.77;38438 B10752.42;39018 B10752.63;39109 B10752.43;39020 B10752.78;39111 B10752.44;39850 B1\
    0752.64;39887 B10752.45;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;40084 \
    B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09041 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1299933) 67108864, degreeTerms% "09041 1;09\
    042 -1;28104 -1;32555 -1;28713 -1;32778 -1;28716 -1;32781 -1;29946 -1;33881 -1;37011 -1;38\
    226 -1;37131 -1;38751 -1;37134 -1;38754 -1;37514 -1;39804 -1;38387 -1;38438 -1;39018 -1;39\
    109 -1;39020 -1;39111 -1;39850 -1;39887 -1;39936 -1;39997 -1;40082 -1;40187 -1;40084 -1;40\
    189 -1;40258 -1;40334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09042 B10752.17;28104 B10752.79;32555 B10752.34;28713 B10752.59;32778 B10752.35;28716 B10752.8\
    0;32781 B10752.36;29946 B10752.60;33881 B10752.37;37011 B10752.71;38226 B10752.38;37131 B10752\
    .61;38751 B10752.107;37134 B10752.72;38754 B10752.108;37514 B10752.62;39804 B10752.109;38387 B\
    10752.77;38438 B10752.42;39018 B10752.63;39109 B10752.43;39020 B10752.78;39111 B10752.44;3985\
    0 B10752.64;39887 B10752.45;39936 B10752.73;39997 B10752.46;40082 B10752.65;40187 B10752.47;40\
    084 B10752.74;40189 B10752.48;40258 B10752.66;40334 B10752.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-52727) 8388608, degreeTerms% "03338 1;0334\
    0 -1;09054 -1;10797 -1;10895 -1;11684 -1;13418 -1;14105 -1;14244 -1;14421 -1;14044 -1;1501\
    9 -1;15106 -1;15362 -1;15456 -1;15567 -1;15634 -1;15740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03340 B10752.0;09054 B10752.96;10797 B10752.106;10895 B10752.95;11684 B10752.92;13418 B10752.1\
    02;14105 B10752.86;14244 B10752.87;14421 B10752.130;14044 B10752.9;15019 B10752.10;15106 B1075\
    2.11;15362 B10752.12;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-361709) 33554432, degreeTerms% "03338 1;03352 \
    -1;06858 -1;10797 -1;08159 -1;11684 -1;10729 -1;14105 -1;11638 -1;14421 -1;13235 -1;15019 -1;1\
    4553 -1;15362 -1;14881 -1;15567 -1;15289 -1;15740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03352 B10752.0;06858 B10752.89;08159 B10752.90;10729 B10752.82;11638 B10752.131;10797 B10752.1\
    06;11684 B10752.92;14105 B10752.86;14421 B10752.130;13235 B10752.2;14553 B10752.4;14881 B10752\
    .6;15289 B10752.8;15019 B10752.10;15362 B10752.12;15567 B10752.14;15740 B10752.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-584257) 67108864, degreeTerms% "03338 1;03347 \
    -1;06969 -1;10895 -1;08159 -1;11684 -1;10874 -1;14244 -1;11638 -1;14421 -1;13365 -1;15106 -1;1\
    4553 -1;15362 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03347 B10752.0;06969 B10752.94;08159 B10752.90;10874 B10752.101;11638 B10752.131;10895 B10752.\
    95;11684 B10752.92;14244 B10752.87;14421 B10752.130;13365 B10752.3;14553 B10752.4;15046 B10752\
    .104;15289 B10752.8;15106 B10752.11;15362 B10752.12;15634 B10752.15;15740 B10752.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-461647) 67108864, degreeTerms% "03338 1;03343 \
    -1;08911 -1;13418 -1;10729 -1;14105 -1;10874 -1;14244 -1;11638 -1;14421 -1;13828 -1;15456 -1;1\
    4881 -1;15567 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03343 B10752.0;08911 B10752.81;10729 B10752.82;10874 B10752.101;11638 B10752.131;13418 B10752.\
    102;14105 B10752.86;14244 B10752.87;14421 B10752.130;13828 B10752.5;14881 B10752.6;15046 B1075\
    2.104;15289 B10752.8;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03338 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-570173) 67108864, degreeTerms% "03338 1;03339 \
    -1;12103 -1;14044 -1;13235 -1;15019 -1;13365 -1;15106 -1;14553 -1;15362 -1;13828 -1;15456 -1;1\
    4881 -1;15567 -1;15046 -1;15634 -1;15289 -1;15740 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03339 B10752.0;12103 B10752.1;13235 B10752.2;13365 B10752.3;14553 B10752.4;13828 B10752.5;1488\
    1 B10752.6;15046 B10752.104;15289 B10752.8;14044 B10752.9;15019 B10752.10;15106 B10752.11;1536\
    2 B10752.12;15456 B10752.105;15567 B10752.14;15634 B10752.15;15740 B10752.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-591737) 67108864, degreeTerms% "09048 1;09\
    054 -1;17845 -1;19711 -1;19723 -1;21018 -1;22872 -1;26962 -1;26977 -1;30854 -1;23116 -1;27\
    186 -1;27193 -1;31146 -1;30692 -1;36951 -1;36958 -1;38004 -1;32568 -1;32807 -1;32831 -1;33\
    908 -1;38227 -1;38776 -1;38790 -1;39815 -1;38444 -1;39117 -1;39122 -1;39888 -1;39998 -1;40\
    190 -1;40197 -1;40335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09054 B10752.17;17845 B10752.18;19711 B10752.19;19723 B10752.20;21018 B10752.21;22872 B10752.2\
    2;26962 B10752.23;26977 B10752.24;30854 B10752.25;23116 B10752.26;27186 B10752.27;27193 B10752\
    .28;31146 B10752.29;30692 B10752.30;36951 B10752.31;36958 B10752.32;38004 B10752.33;32568 B107\
    52.34;32807 B10752.35;32831 B10752.36;33908 B10752.37;38227 B10752.38;38776 B10752.107;38790 B\
    10752.108;39815 B10752.109;38444 B10752.42;39117 B10752.43;39122 B10752.44;39888 B10752.132;39\
    998 B10752.46;40190 B10752.47;40197 B10752.48;40335 B10752.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10928
end
end

/- ENReplay.Batches.Degree.B0171 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows10944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-267999) 33554432, degreeTerms% "09048 1;09053 -\
    1;18576 -1;19711 -1;20399 -1;21018 -1;26481 -1;26962 -1;28976 -1;30854 -1;26824 -1;27186 -1;30\
    971 -1;31146 -1;36842 -1;36951 -1;37966 -1;38004 -1;28730 -1;32807 -1;29970 -1;33908 -1;37160 \
    -1;38776 -1;37529 -1;39815 -1;39026 -1;39117 -1;39851 -1;39888 -1;40085 -1;40190 -1;40259 -1;4\
    0335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09053 B10944.0;18576 B10944.1;19711 B10944.2;20399 B10944.3;21018 B10944.4;26481 B10944.5;2696\
    2 B10944.6;28976 B10944.7;30854 B10944.8;26824 B10944.9;27186 B10944.10;30971 B10944.11;31146 \
    B10944.12;36842 B10944.13;36951 B10944.14;37966 B10944.15;38004 B10944.16;28730 B10944.17;3280\
    7 B10944.18;29970 B10944.19;33908 B10944.20;37160 B10944.21;38776 B10944.22;37529 B10944.23;39\
    815 B10944.24;39026 B10944.25;39117 B10944.26;39851 B10944.27;39888 B10944.28;40085 B10944.29;\
    40190 B10944.30;40259 B10944.31;40335 B10944.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-537225) 67108864, degreeTerms% "09048 1;09052 -\
    1;18609 -1;19723 -1;20399 -1;21018 -1;26493 -1;26977 -1;28976 -1;30854 -1;26838 -1;27193 -1;30\
    971 -1;31146 -1;36856 -1;36958 -1;37966 -1;38004 -1;28760 -1;32831 -1;29970 -1;33908 -1;37184 \
    -1;38790 -1;37529 -1;39815 -1;39031 -1;39122 -1;39851 -1;39888 -1;40092 -1;40197 -1;40259 -1;4\
    0335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09052 B10944.0;18609 B10944.33;19723 B10944.34;20399 B10944.3;21018 B10944.4;26493 B10944\
      .35;26977 B10944.36;28976 B10944.7;30854 B10944.8;26838 B10944.37;27193 B10944.38;30971 \
      B10944.11;31146 B10944.12;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.1\
      6;28760 B10944.41;32831 B10944.42;29970 B10944.19;33908 B10944.20;37184 B10944.43;38790 \
      B10944.44;37529 B10944.23;39815 B10944.24;39031 B10944.45;39122 B10944.46;39851 B10944.2\
      7;39888 B10944.28;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-910159) 67108864, degreeTerms% "09048 1;09051 -\
    1;22505 -1;22872 -1;26481 -1;26962 -1;26493 -1;26977 -1;28976 -1;30854 -1;30348 -1;30692 -1;36\
    842 -1;36951 -1;36856 -1;36958 -1;37966 -1;38004 -1;37015 -1;38227 -1;37160 -1;38776 -1;37184 \
    -1;38790 -1;37529 -1;39815 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40197 -1;40259 -1;4\
    0335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09051 B10944.0;22505 B10944.49;22872 B10944.50;26481 B10944.5;26962 B10944.6;26493 B10944\
      .35;26977 B10944.36;28976 B10944.7;30854 B10944.8;30348 B10944.51;30692 B10944.52;36842 \
      B10944.13;36951 B10944.14;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.1\
      6;37015 B10944.53;38227 B10944.54;37160 B10944.21;38776 B10944.22;37184 B10944.43;38790 \
      B10944.44;37529 B10944.23;39815 B10944.24;39937 B10944.55;39998 B10944.56;40085 B10944.2\
      9;40190 B10944.30;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-541323) 67108864, degreeTerms% "09048 1;09050 -\
    1;22610 -1;23116 -1;26824 -1;27186 -1;26838 -1;27193 -1;30971 -1;31146 -1;30348 -1;30692 -1;36\
    842 -1;36951 -1;36856 -1;36958 -1;37966 -1;38004 -1;38393 -1;38444 -1;39026 -1;39117 -1;39031 \
    -1;39122 -1;39851 -1;39888 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40197 -1;40259 -1;4\
    0335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09050 B10944.0;22610 B10944.57;23116 B10944.58;26824 B10944.9;27186 B10944.10;26838 B10944.37;\
    27193 B10944.38;30971 B10944.11;31146 B10944.12;30348 B10944.51;30692 B10944.52;36842 B10944.1\
    3;36951 B10944.14;36856 B10944.39;36958 B10944.40;37966 B10944.15;38004 B10944.16;38393 B10944\
    .59;38444 B10944.60;39026 B10944.25;39117 B10944.26;39031 B10944.45;39122 B10944.46;39851 B109\
    44.27;39888 B10944.28;39937 B10944.55;39998 B10944.56;40085 B10944.29;40190 B10944.30;40092 B1\
    0944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09048 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1266195) 67108864, degreeTerms% "09048 1;09\
    049 -1;28117 -1;32568 -1;28730 -1;32807 -1;28760 -1;32831 -1;29970 -1;33908 -1;37015 -1;38\
    227 -1;37160 -1;38776 -1;37184 -1;38790 -1;37529 -1;39815 -1;38393 -1;38444 -1;39026 -1;39\
    117 -1;39031 -1;39122 -1;39851 -1;39888 -1;39937 -1;39998 -1;40085 -1;40190 -1;40092 -1;40\
    197 -1;40259 -1;40335 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09049 B10944.0;28117 B10944.61;32568 B10944.62;28730 B10944.17;32807 B10944.18;28760 B109\
      44.41;32831 B10944.42;29970 B10944.19;33908 B10944.20;37015 B10944.53;38227 B10944.54;37\
      160 B10944.21;38776 B10944.22;37184 B10944.43;38790 B10944.44;37529 B10944.23;39815 B109\
      44.24;38393 B10944.59;38444 B10944.60;39026 B10944.25;39117 B10944.26;39031 B10944.45;39\
      122 B10944.46;39851 B10944.27;39888 B10944.28;39937 B10944.55;39998 B10944.56;40085 B109\
      44.29;40190 B10944.30;40092 B10944.47;40197 B10944.48;40259 B10944.31;40335 B10944.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-113607) 4194304, degreeTerms% "03375 1;0337\
    7 -1;09061 -1;10804 -1;10902 -1;11697 -1;13429 -1;14125 -1;14257 -1;14433 -1;13998 -1;1497\
    2 -1;15080 -1;15368 -1;15466 -1;15578 -1;15647 -1;15751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03377 B10944.63;09061 B10944.64;10804 B10944.65;10902 B10944.66;11697 B10944.67;13429 B10944.6\
    8;14125 B10944.69;14257 B10944.70;14433 B10944.71;13998 B10944.72;14972 B10944.73;15080 B10944\
    .74;15368 B10944.75;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-699261) 67108864, degreeTerms% "03375 1;03389 -\
    1;06871 -1;10804 -1;08171 -1;11697 -1;10748 -1;14125 -1;11651 -1;14433 -1;13153 -1;14972 -1;14\
    559 -1;15368 -1;14893 -1;15578 -1;15301 -1;15751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03389 B10944.63;06871 B10944.80;08171 B10944.81;10748 B10944.82;11651 B10944.83;10804 B10944.6\
    5;11697 B10944.67;14125 B10944.69;14433 B10944.71;13153 B10944.84;14559 B10944.85;14893 B10944\
    .86;15301 B10944.87;14972 B10944.73;15368 B10944.75;15578 B10944.77;15751 B10944.79"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-338049) 8388608, degreeTerms% "03375 1;0338\
    4 -1;06982 -1;10902 -1;08171 -1;11697 -1;10887 -1;14257 -1;11651 -1;14433 -1;13333 -1;1508\
    0 -1;14559 -1;15368 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03384 B10944.63;06982 B10944.88;08171 B10944.81;10887 B10944.89;11651 B10944.83;10902 B10944.6\
    6;11697 B10944.67;14257 B10944.70;14433 B10944.71;13333 B10944.90;14559 B10944.85;15051 B10944\
    .91;15301 B10944.87;15080 B10944.74;15368 B10944.75;15647 B10944.78;15751 B10944.79"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-934787) 67108864, degreeTerms% "03375 1;03380 -\
    1;08952 -1;13429 -1;10748 -1;14125 -1;10887 -1;14257 -1;11651 -1;14433 -1;13855 -1;15466 -1;14\
    893 -1;15578 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03380 B10944.63;08952 B10944.92;10748 B10944.82;10887 B10944.89;11651 B10944.83;13429 B10944.6\
    8;14125 B10944.69;14257 B10944.70;14433 B10944.71;13855 B10944.93;14893 B10944.86;15051 B10944\
    .91;15301 B10944.87;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03375 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-308287) 16777216, degreeTerms% "03375 1;03376 -\
    1;12044 -1;13998 -1;13153 -1;14972 -1;13333 -1;15080 -1;14559 -1;15368 -1;13855 -1;15466 -1;14\
    893 -1;15578 -1;15051 -1;15647 -1;15301 -1;15751 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03376 B10944.63;12044 B10944.94;13153 B10944.84;13333 B10944.90;14559 B10944.85;13855 B10944.9\
    3;14893 B10944.86;15051 B10944.91;15301 B10944.87;13998 B10944.72;14972 B10944.73;15080 B10944\
    .74;15368 B10944.75;15466 B10944.76;15578 B10944.77;15647 B10944.78;15751 B10944.79"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-641465) 67108864, degreeTerms% "09055 1;09\
    061 -1;17846 -1;19712 -1;19724 -1;21020 -1;22876 -1;26964 -1;26978 -1;30856 -1;23109 -1;27\
    177 -1;27191 -1;31142 -1;30695 -1;36952 -1;36959 -1;38005 -1;32569 -1;32808 -1;32832 -1;33\
    909 -1;38228 -1;38777 -1;38791 -1;39816 -1;38441 -1;39114 -1;39121 -1;39889 -1;39999 -1;40\
    191 -1;40198 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09061 B10944.0;17846 B10944.95;19712 B10944.2;19724 B10944.34;21020 B10944.4;22876 B10944\
      .50;26964 B10944.6;26978 B10944.36;30856 B10944.8;23109 B10944.58;27177 B10944.10;27191 \
      B10944.38;31142 B10944.12;30695 B10944.52;36952 B10944.14;36959 B10944.40;38005 B10944.1\
      6;32569 B10944.62;32808 B10944.18;32832 B10944.42;33909 B10944.20;38228 B10944.54;38777 \
      B10944.22;38791 B10944.44;39816 B10944.24;38441 B10944.60;39114 B10944.26;39121 B10944.4\
      6;39889 B10944.96;39999 B10944.56;40191 B10944.30;40198 B10944.48;40336 B10944.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-172367) 67108864, degreeTerms% "09055 1;09\
    060 -1;18577 -1;19712 -1;20400 -1;21020 -1;26483 -1;26964 -1;28978 -1;30856 -1;26813 -1;27\
    177 -1;30966 -1;31142 -1;36843 -1;36952 -1;37967 -1;38005 -1;28732 -1;32808 -1;29971 -1;33\
    909 -1;37161 -1;38777 -1;37530 -1;39816 -1;39023 -1;39114 -1;39852 -1;39889 -1;40086 -1;40\
    191 -1;40260 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09060 B10944.0;18577 B10944.1;19712 B10944.2;20400 B10944.3;21020 B10944.4;26483 B10944.5;2696\
    4 B10944.6;28978 B10944.7;30856 B10944.8;26813 B10944.9;27177 B10944.10;30966 B10944.11;31142 \
    B10944.12;36843 B10944.13;36952 B10944.14;37967 B10944.15;38005 B10944.16;28732 B10944.17;3280\
    8 B10944.18;29971 B10944.19;33909 B10944.20;37161 B10944.21;38777 B10944.22;37530 B10944.23;39\
    816 B10944.24;39023 B10944.25;39114 B10944.26;39852 B10944.97;39889 B10944.96;40086 B10944.29;\
    40191 B10944.30;40260 B10944.31;40336 B10944.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-258567) 67108864, degreeTerms% "09055 1;09\
    059 -1;18610 -1;19724 -1;20400 -1;21020 -1;26494 -1;26978 -1;28978 -1;30856 -1;26835 -1;27\
    191 -1;30966 -1;31142 -1;36857 -1;36959 -1;37967 -1;38005 -1;28761 -1;32832 -1;29971 -1;33\
    909 -1;37185 -1;38791 -1;37530 -1;39816 -1;39030 -1;39121 -1;39852 -1;39889 -1;40093 -1;40\
    198 -1;40260 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09059 B10944.0;18610 B10944.33;19724 B10944.34;20400 B10944.3;21020 B10944.4;26494 B10944\
      .35;26978 B10944.36;28978 B10944.7;30856 B10944.8;26835 B10944.37;27191 B10944.38;30966 \
      B10944.11;31142 B10944.12;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.1\
      6;28761 B10944.41;32832 B10944.42;29971 B10944.19;33909 B10944.20;37185 B10944.43;38791 \
      B10944.44;37530 B10944.23;39816 B10944.24;39030 B10944.45;39121 B10944.46;39852 B10944.9\
      7;39889 B10944.96;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-102307) 67108864, degreeTerms% "09055 1;09\
    058 -1;22512 -1;22876 -1;26483 -1;26964 -1;26494 -1;26978 -1;28978 -1;30856 -1;30351 -1;30\
    695 -1;36843 -1;36952 -1;36857 -1;36959 -1;37967 -1;38005 -1;37017 -1;38228 -1;37161 -1;38\
    777 -1;37185 -1;38791 -1;37530 -1;39816 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40\
    198 -1;40260 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09058 B10944.0;22512 B10944.49;22876 B10944.50;26483 B10944.5;26964 B10944.6;26494 B10944\
      .35;26978 B10944.36;28978 B10944.7;30856 B10944.8;30351 B10944.51;30695 B10944.52;36843 \
      B10944.13;36952 B10944.14;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.1\
      6;37017 B10944.53;38228 B10944.54;37161 B10944.21;38777 B10944.22;37185 B10944.43;38791 \
      B10944.44;37530 B10944.23;39816 B10944.24;39938 B10944.55;39999 B10944.56;40086 B10944.2\
      9;40191 B10944.30;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-296687) 67108864, degreeTerms% "09055 1;09\
    057 -1;22603 -1;23109 -1;26813 -1;27177 -1;26835 -1;27191 -1;30966 -1;31142 -1;30351 -1;30\
    695 -1;36843 -1;36952 -1;36857 -1;36959 -1;37967 -1;38005 -1;38390 -1;38441 -1;39023 -1;39\
    114 -1;39030 -1;39121 -1;39852 -1;39889 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40\
    198 -1;40260 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09057 B10944.0;22603 B10944.57;23109 B10944.58;26813 B10944.9;27177 B10944.10;26835 B10944.37;\
    27191 B10944.38;30966 B10944.11;31142 B10944.12;30351 B10944.51;30695 B10944.52;36843 B10944.1\
    3;36952 B10944.14;36857 B10944.39;36959 B10944.40;37967 B10944.15;38005 B10944.16;38390 B10944\
    .59;38441 B10944.60;39023 B10944.25;39114 B10944.26;39030 B10944.45;39121 B10944.46;39852 B109\
    44.97;39889 B10944.96;39938 B10944.55;39999 B10944.56;40086 B10944.29;40191 B10944.30;40093 B1\
    0944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09055 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-568861) 33554432, degreeTerms% "09055 1;09\
    056 -1;28118 -1;32569 -1;28732 -1;32808 -1;28761 -1;32832 -1;29971 -1;33909 -1;37017 -1;38\
    228 -1;37161 -1;38777 -1;37185 -1;38791 -1;37530 -1;39816 -1;38390 -1;38441 -1;39023 -1;39\
    114 -1;39030 -1;39121 -1;39852 -1;39889 -1;39938 -1;39999 -1;40086 -1;40191 -1;40093 -1;40\
    198 -1;40260 -1;40336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09056 B10944.0;28118 B10944.61;32569 B10944.62;28732 B10944.17;32808 B10944.18;28761 B109\
      44.41;32832 B10944.42;29971 B10944.19;33909 B10944.20;37017 B10944.53;38228 B10944.54;37\
      161 B10944.21;38777 B10944.22;37185 B10944.43;38791 B10944.44;37530 B10944.23;39816 B109\
      44.24;38390 B10944.59;38441 B10944.60;39023 B10944.25;39114 B10944.26;39030 B10944.45;39\
      121 B10944.46;39852 B10944.97;39889 B10944.96;39938 B10944.55;39999 B10944.56;40086 B109\
      44.29;40191 B10944.30;40093 B10944.47;40198 B10944.48;40260 B10944.31;40336 B10944.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1518851) 67108864, degreeTerms% "03396 1;03398 \
    -1;09067 -1;10815 -2;11704 -1;13424 -1;14132 -2;14439 -1;14050 -1;15037 -2;15374 -1;15462 -1;1\
    5584 -2;15757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03398 B10944.63;09067 B10944.64;10815 B10944.98;10815 B10944.66;11704 B10944.67;13424 B10944.9\
    9;14132 B10944.69;14132 B10944.70;14439 B10944.71;14050 B10944.72;15037 B10944.100;15037 B1094\
    4.74;15374 B10944.75;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-87473) 67108864, degreeTerms% "03396 1;0340\
    5 -1;06885 -1;10815 -1;08177 -1;11704 -1;10762 -1;14132 -1;11657 -1;14439 -1;13269 -1;1503\
    7 -1;14569 -1;15374 -1;14914 -1;15584 -1;15315 -1;15757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03405 B10944.102;06885 B10944.80;08177 B10944.81;10762 B10944.82;11657 B10944.83;10815 B10944.\
    98;11704 B10944.67;14132 B10944.69;14439 B10944.71;13269 B10944.84;14569 B10944.85;14914 B1094\
    4.86;15315 B10944.87;15037 B10944.100;15374 B10944.75;15584 B10944.77;15757 B10944.79"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-87473) 67108864, degreeTerms% "03396 1;0340\
    5 -1;06885 -1;10815 -1;08177 -1;11704 -1;10762 -1;14132 -1;11657 -1;14439 -1;13269 -1;1503\
    7 -1;14569 -1;15374 -1;14914 -1;15584 -1;15315 -1;15757 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-58015) 4194304, degreeTerms% "03396 1;03401 -1;\
    08918 -1;13424 -1;10762 -2;14132 -2;11657 -1;14439 -1;13835 -1;15462 -1;14914 -2;15584 -2;1531\
    5 -1;15757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03401 B10944.63;08918 B10944.92;10762 B10944.82;10762 B10944.103;11657 B10944.83;13424 B10944.\
    99;14132 B10944.69;14132 B10944.70;14439 B10944.71;13835 B10944.93;14914 B10944.86;14914 B1094\
    4.104;15315 B10944.87;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03396 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (251853) 33554432, degreeTerms% "03396 1;0339\
    7 -1;12116 -1;14050 -1;13269 -2;15037 -2;14569 -1;15374 -1;13835 -1;15462 -1;14914 -2;1558\
    4 -2;15315 -1;15757 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03397 B10944.63;12116 B10944.94;13269 B10944.84;13269 B10944.90;14569 B10944.85;13835 B10944.9\
    3;14914 B10944.86;14914 B10944.104;15315 B10944.87;14050 B10944.72;15037 B10944.100;15037 B109\
    44.74;15374 B10944.75;15462 B10944.101;15584 B10944.77;15584 B10944.78;15757 B10944.79"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-66443) 2097152, degreeTerms% "09062 1;0906\
    7 -1;17847 -1;19714 -2;21021 -1;22873 -1;26965 -2;30857 -1;23117 -1;27188 -2;31147 -1;3069\
    3 -1;36953 -2;38006 -1;32570 -1;32810 -2;33910 -1;38229 -1;38778 -2;39817 -1;38445 -1;3911\
    9 -2;39890 -1;40000 -1;40192 -2;40337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09067 B10944.0;17847 B10944.95;19714 B10944.2;19714 B10944.34;21021 B10944.4;22873 B10944\
      .50;26965 B10944.6;26965 B10944.36;30857 B10944.8;23117 B10944.58;27188 B10944.10;27188 \
      B10944.38;31147 B10944.12;30693 B10944.52;36953 B10944.14;36953 B10944.40;38006 B10944.1\
      6;32570 B10944.62;32810 B10944.18;32810 B10944.42;33910 B10944.20;38229 B10944.54;38778 \
      B10944.22;38778 B10944.44;39817 B10944.24;38445 B10944.60;39119 B10944.26;39119 B10944.4\
      6;39890 B10944.28;40000 B10944.56;40192 B10944.30;40192 B10944.48;40337 B10944.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-905481) 67108864, degreeTerms% "09062 1;09066 -\
    1;18582 -1;19714 -1;20401 -1;21021 -1;26485 -1;26965 -1;28979 -1;30857 -1;26828 -1;27188 -1;30\
    972 -1;31147 -1;36846 -1;36953 -1;37968 -1;38006 -1;28734 -1;32810 -1;29972 -1;33910 -1;37163 \
    -1;38778 -1;37531 -1;39817 -1;39028 -1;39119 -1;39853 -1;39890 -1;40087 -1;40192 -1;40261 -1;4\
    0337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09066 B10944.105;18582 B10944.1;19714 B10944.2;20401 B10944.3;21021 B10944.4;26485 B10944.5;26\
    965 B10944.6;28979 B10944.7;30857 B10944.8;26828 B10944.9;27188 B10944.10;30972 B10944.11;3114\
    7 B10944.12;36846 B10944.13;36953 B10944.14;37968 B10944.15;38006 B10944.16;28734 B10944.17;32\
    810 B10944.18;29972 B10944.19;33910 B10944.20;37163 B10944.21;38778 B10944.22;37531 B10944.23;\
    39817 B10944.24;39028 B10944.25;39119 B10944.26;39853 B10944.27;39890 B10944.28;40087 B10944.2\
    9;40192 B10944.30;40261 B10944.31;40337 B10944.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-905481) 67108864, degreeTerms% "09062 1;09066 -\
    1;18582 -1;19714 -1;20401 -1;21021 -1;26485 -1;26965 -1;28979 -1;30857 -1;26828 -1;27188 -1;30\
    972 -1;31147 -1;36846 -1;36953 -1;37968 -1;38006 -1;28734 -1;32810 -1;29972 -1;33910 -1;37163 \
    -1;38778 -1;37531 -1;39817 -1;39028 -1;39119 -1;39853 -1;39890 -1;40087 -1;40192 -1;40261 -1;4\
    0337 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (94629) 67108864, degreeTerms% "09062 1;0906\
    5 -1;22506 -1;22873 -1;26485 -2;26965 -2;28979 -1;30857 -1;30349 -1;30693 -1;36846 -2;3695\
    3 -2;37968 -1;38006 -1;37018 -1;38229 -1;37163 -2;38778 -2;37531 -1;39817 -1;39939 -1;4000\
    0 -1;40087 -2;40192 -2;40261 -1;40337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09065 B10944.0;22506 B10944.49;22873 B10944.50;26485 B10944.5;26965 B10944.6;26485 B10944.106;\
    26965 B10944.36;28979 B10944.7;30857 B10944.8;30349 B10944.51;30693 B10944.52;36846 B10944.13;\
    36953 B10944.14;36846 B10944.107;36953 B10944.40;37968 B10944.15;38006 B10944.16;37018 B10944.\
    53;38229 B10944.54;37163 B10944.21;38778 B10944.22;37163 B10944.43;38778 B10944.44;37531 B1094\
    4.23;39817 B10944.24;39939 B10944.55;40000 B10944.56;40087 B10944.29;40192 B10944.30;40087 B10\
    944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-28377) 2097152, degreeTerms% "09062 1;0906\
    4 -1;22611 -1;23117 -1;26828 -2;27188 -2;30972 -1;31147 -1;30349 -1;30693 -1;36846 -2;3695\
    3 -2;37968 -1;38006 -1;38394 -1;38445 -1;39028 -2;39119 -2;39853 -1;39890 -1;39939 -1;4000\
    0 -1;40087 -2;40192 -2;40261 -1;40337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09064 B10944.0;22611 B10944.57;23117 B10944.58;26828 B10944.9;27188 B10944.10;26828 B10944.37;\
    27188 B10944.38;30972 B10944.11;31147 B10944.12;30349 B10944.51;30693 B10944.52;36846 B10944.1\
    3;36953 B10944.14;36846 B10944.107;36953 B10944.40;37968 B10944.15;38006 B10944.16;38394 B1094\
    4.59;38445 B10944.60;39028 B10944.25;39119 B10944.26;39028 B10944.45;39119 B10944.46;39853 B10\
    944.27;39890 B10944.28;39939 B10944.55;40000 B10944.56;40087 B10944.29;40192 B10944.30;40087 B\
    10944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09062 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-735567) 33554432, degreeTerms% "09062 1;09063 \
    -1;28119 -1;32570 -1;28734 -2;32810 -2;29972 -1;33910 -1;37018 -1;38229 -1;37163 -2;38778 -2;3\
    7531 -1;39817 -1;38394 -1;38445 -1;39028 -2;39119 -2;39853 -1;39890 -1;39939 -1;40000 -1;4008\
    7 -2;40192 -2;40261 -1;40337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09063 B10944.0;28119 B10944.61;32570 B10944.62;28734 B10944.17;32810 B10944.18;28734 B109\
      44.41;32810 B10944.42;29972 B10944.19;33910 B10944.20;37018 B10944.53;38229 B10944.54;37\
      163 B10944.21;38778 B10944.22;37163 B10944.43;38778 B10944.44;37531 B10944.23;39817 B109\
      44.24;38394 B10944.59;38445 B10944.60;39028 B10944.25;39119 B10944.26;39028 B10944.45;39\
      119 B10944.46;39853 B10944.27;39890 B10944.28;39939 B10944.55;40000 B10944.56;40087 B109\
      44.29;40192 B10944.30;40087 B10944.47;40192 B10944.48;40261 B10944.31;40337 B10944.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3963317) 67108864, degreeTerms% "03425 1;0\
    3427 -1;09074 -1;10822 -1;10863 -1;11715 -1;13439 -1;14146 -1;14218 -1;14449 -1;14005 -1;1\
    5030 -1;15007 -1;15379 -1;15476 -1;15598 -1;15616 -1;15768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03427 B10944.63;09074 B10944.64;10822 B10944.98;10863 B10944.108;11715 B10944.67;13439 B10944.\
    68;14146 B10944.69;14218 B10944.70;14449 B10944.71;14005 B10944.109;15030 B10944.100;15007 B10\
    944.110;15379 B10944.75;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (261845) 33554432, degreeTerms% "03425 1;03439 -\
    1;06899 -1;10822 -1;08187 -1;11715 -1;10790 -1;14146 -1;11669 -1;14449 -1;13255 -1;15030 -1;14\
    574 -1;15379 -1;14935 -1;15598 -1;15325 -1;15768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03439 B10944.63;06899 B10944.80;08187 B10944.81;10790 B10944.82;11669 B10944.83;10822 B10944.9\
    8;11715 B10944.67;14146 B10944.69;14449 B10944.71;13255 B10944.84;14574 B10944.85;14935 B10944\
    .86;15325 B10944.87;15030 B10944.100;15379 B10944.75;15598 B10944.77;15768 B10944.79"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-411051) 67108864, degreeTerms% "03425 1;03434 \
    -1;06925 -1;10863 -1;08187 -1;11715 -1;10840 -1;14218 -1;11669 -1;14449 -1;13178 -1;15007 -1;1\
    4574 -1;15379 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03434 B10944.63;06925 B10944.88;08187 B10944.81;10840 B10944.103;11669 B10944.83;10863 B10944.\
    108;11715 B10944.67;14218 B10944.70;14449 B10944.71;13178 B10944.90;14574 B10944.85;14975 B109\
    44.104;15325 B10944.87;15007 B10944.110;15379 B10944.75;15616 B10944.78;15768 B10944.79"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-208673) 67108864, degreeTerms% "03425 1;03430 \
    -1;08966 -1;13439 -1;10790 -1;14146 -1;10840 -1;14218 -1;11669 -1;14449 -1;13862 -1;15476 -1;1\
    4935 -1;15598 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03430 B10944.63;08966 B10944.92;10790 B10944.82;10840 B10944.103;11669 B10944.83;13439 B10944.\
    68;14146 B10944.69;14218 B10944.70;14449 B10944.71;13862 B10944.93;14935 B10944.86;14975 B1094\
    4.104;15325 B10944.87;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03425 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1231387) 33554432, degreeTerms% "03425 1;0\
    3426 -1;12051 -1;14005 -1;13255 -1;15030 -1;13178 -1;15007 -1;14574 -1;15379 -1;13862 -1;1\
    5476 -1;14935 -1;15598 -1;14975 -1;15616 -1;15325 -1;15768 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03426 B10944.63;12051 B10944.111;13255 B10944.84;13178 B10944.90;14574 B10944.85;13862 B10944.\
    93;14935 B10944.86;14975 B10944.104;15325 B10944.87;14005 B10944.109;15030 B10944.100;15007 B1\
    0944.110;15379 B10944.75;15476 B10944.76;15598 B10944.77;15616 B10944.78;15768 B10944.79"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-200039) 33554432, degreeTerms% "09068 1;09074 -\
    1;17848 -1;19715 -1;19718 -1;21023 -1;22877 -1;26966 -1;26974 -1;30859 -1;23110 -1;27187 -1;27\
    179 -1;31144 -1;30696 -1;36954 -1;36956 -1;38007 -1;32571 -1;32811 -1;32818 -1;33911 -1;38230 \
    -1;38779 -1;38785 -1;39818 -1;38443 -1;39118 -1;39116 -1;39891 -1;40001 -1;40193 -1;40195 -1;4\
    0338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09074 B10944.0;17848 B10944.95;19715 B10944.2;19718 B10944.34;21023 B10944.4;22877 B10944.50;2\
    6966 B10944.6;26974 B10944.36;30859 B10944.8;23110 B10944.112;27187 B10944.10;27179 B10944.38;\
    31144 B10944.113;30696 B10944.52;36954 B10944.14;36956 B10944.40;38007 B10944.16;32571 B10944.\
    62;32811 B10944.18;32818 B10944.42;33911 B10944.20;38230 B10944.54;38779 B10944.22;38785 B1094\
    4.44;39818 B10944.24;38443 B10944.114;39118 B10944.26;39116 B10944.46;39891 B10944.115;40001 B\
    10944.56;40193 B10944.30;40195 B10944.48;40338 B10944.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-88783) 8388608, degreeTerms% "09068 1;0907\
    3 -1;18583 -1;19715 -1;20402 -1;21023 -1;26487 -1;26966 -1;28981 -1;30859 -1;26826 -1;2718\
    7 -1;30969 -1;31144 -1;36848 -1;36954 -1;37969 -1;38007 -1;28735 -1;32811 -1;29973 -1;3391\
    1 -1;37164 -1;38779 -1;37532 -1;39818 -1;39027 -1;39118 -1;39854 -1;39891 -1;40088 -1;4019\
    3 -1;40262 -1;40338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09073 B10944.0;18583 B10944.1;19715 B10944.2;20402 B10944.3;21023 B10944.4;26487 B10944.5\
      \x3b26966 B10944.6;28981 B10944.7;30859 B10944.8;26826 B10944.9;27187 B10944.10;30969 B1\
      0944.116;31144 B10944.113;36848 B10944.13;36954 B10944.14;37969 B10944.15;38007 B10944.1\
      6;28735 B10944.17;32811 B10944.18;29973 B10944.19;33911 B10944.20;37164 B10944.21;38779 \
      B10944.22;37532 B10944.23;39818 B10944.24;39027 B10944.25;39118 B10944.26;39854 B10944.1\
      17;39891 B10944.115;40088 B10944.29;40193 B10944.30;40262 B10944.31;40338 B10944.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-682599) 67108864, degreeTerms% "09068 1;09072 -\
    1;18589 -1;19718 -1;20402 -1;21023 -1;26490 -1;26974 -1;28981 -1;30859 -1;26817 -1;27179 -1;30\
    969 -1;31144 -1;36852 -1;36956 -1;37969 -1;38007 -1;28749 -1;32818 -1;29973 -1;33911 -1;37171 \
    -1;38785 -1;37532 -1;39818 -1;39025 -1;39116 -1;39854 -1;39891 -1;40090 -1;40195 -1;40262 -1;4\
    0338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09072 B10944.0;18589 B10944.33;19718 B10944.34;20402 B10944.3;21023 B10944.4;26490 B10944\
      .106;26974 B10944.36;28981 B10944.7;30859 B10944.8;26817 B10944.37;27179 B10944.38;3096\
      9 B10944.116;31144 B10944.113;36852 B10944.107;36956 B10944.40;37969 B10944.15;38007 B10\
      944.16;28749 B10944.41;32818 B10944.42;29973 B10944.19;33911 B10944.20;37171 B10944.43;3\
      8785 B10944.44;37532 B10944.23;39818 B10944.24;39025 B10944.45;39116 B10944.46;39854 B10\
      944.117;39891 B10944.115;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-748139) 67108864, degreeTerms% "09068 1;09071 -\
    1;22513 -1;22877 -1;26487 -1;26966 -1;26490 -1;26974 -1;28981 -1;30859 -1;30352 -1;30696 -1;36\
    848 -1;36954 -1;36852 -1;36956 -1;37969 -1;38007 -1;37020 -1;38230 -1;37164 -1;38779 -1;37171 \
    -1;38785 -1;37532 -1;39818 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;40195 -1;40262 -1;4\
    0338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09071 B10944.0;22513 B10944.49;22877 B10944.50;26487 B10944.5;26966 B10944.6;26490 B10944.106;\
    26974 B10944.36;28981 B10944.7;30859 B10944.8;30352 B10944.51;30696 B10944.52;36848 B10944.13;\
    36954 B10944.14;36852 B10944.107;36956 B10944.40;37969 B10944.15;38007 B10944.16;37020 B10944.\
    53;38230 B10944.54;37164 B10944.21;38779 B10944.22;37171 B10944.43;38785 B10944.44;37532 B1094\
    4.23;39818 B10944.24;39940 B10944.55;40001 B10944.56;40088 B10944.29;40193 B10944.30;40090 B10\
    944.47;40195 B10944.48;40262 B10944.31;40338 B10944.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-40685) 8388608, degreeTerms% "09068 1;0907\
    0 -1;22604 -1;23110 -1;26826 -1;27187 -1;26817 -1;27179 -1;30969 -1;31144 -1;30352 -1;3069\
    6 -1;36848 -1;36954 -1;36852 -1;36956 -1;37969 -1;38007 -1;38392 -1;38443 -1;39027 -1;3911\
    8 -1;39025 -1;39116 -1;39854 -1;39891 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;4019\
    5 -1;40262 -1;40338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09070 B10944.0;22604 B10944.118;23110 B10944.112;26826 B10944.9;27187 B10944.10;26817 B10\
      944.37;27179 B10944.38;30969 B10944.116;31144 B10944.113;30352 B10944.51;30696 B10944.52\
      \x3b36848 B10944.13;36954 B10944.14;36852 B10944.107;36956 B10944.40;37969 B10944.15;380\
      07 B10944.16;38392 B10944.119;38443 B10944.114;39027 B10944.25;39118 B10944.26;39025 B10\
      944.45;39116 B10944.46;39854 B10944.117;39891 B10944.115;39940 B10944.55;40001 B10944.56\
      \x3b40088 B10944.29;40193 B10944.30;40090 B10944.47;40195 B10944.48;40262 B10944.31;4033\
      8 B10944.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09068 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3622569) 67108864, degreeTerms% "09068 1;09\
    069 -1;28120 -1;32571 -1;28735 -1;32811 -1;28749 -1;32818 -1;29973 -1;33911 -1;37020 -1;38\
    230 -1;37164 -1;38779 -1;37171 -1;38785 -1;37532 -1;39818 -1;38392 -1;38443 -1;39027 -1;39\
    118 -1;39025 -1;39116 -1;39854 -1;39891 -1;39940 -1;40001 -1;40088 -1;40193 -1;40090 -1;40\
    195 -1;40262 -1;40338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09069 B10944.0;28120 B10944.61;32571 B10944.62;28735 B10944.17;32811 B10944.18;28749 B109\
      44.41;32818 B10944.42;29973 B10944.19;33911 B10944.20;37020 B10944.53;38230 B10944.54;37\
      164 B10944.21;38779 B10944.22;37171 B10944.43;38785 B10944.44;37532 B10944.23;39818 B109\
      44.24;38392 B10944.119;38443 B10944.114;39027 B10944.25;39118 B10944.26;39025 B10944.45;\
      39116 B10944.46;39854 B10944.117;39891 B10944.115;39940 B10944.55;40001 B10944.56;40088 \
      B10944.29;40193 B10944.30;40090 B10944.47;40195 B10944.48;40262 B10944.31;40338 B10944.3\
      2"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-247355) 33554432, degreeTerms% "03467 1;03469 -\
    1;09081 -1;10830 -1;10921 -1;11735 -1;13446 -1;14212 -1;14285 -1;14468 -1;13971 -1;14960 -1;15\
    073 -1;15363 -1;15487 -1;15611 -1;15679 -1;15781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03469 B10944.63;09081 B10944.64;10830 B10944.65;10921 B10944.66;11735 B10944.67;13446 B10944.6\
    8;14212 B10944.69;14285 B10944.70;14468 B10944.71;13971 B10944.72;14960 B10944.73;15073 B10944\
    .74;15363 B10944.120;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-143557) 33554432, degreeTerms% "03467 1;03477 -\
    1;06913 -1;10830 -1;08200 -1;11735 -1;10828 -1;14212 -1;11734 -1;14468 -1;13141 -1;14960 -1;14\
    554 -1;15363 -1;14956 -1;15611 -1;15360 -1;15781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03477 B10944.63;06913 B10944.80;08200 B10944.81;10828 B10944.82;11734 B10944.83;10830 B10944.6\
    5;11735 B10944.67;14212 B10944.69;14468 B10944.71;13141 B10944.84;14554 B10944.121;14956 B1094\
    4.86;15360 B10944.87;14960 B10944.73;15363 B10944.120;15611 B10944.77;15781 B10944.79"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-110235) 33554432, degreeTerms% "03467 1;03473 -\
    1;06996 -1;10921 -1;08200 -1;11735 -1;10920 -1;14285 -1;11734 -1;14468 -1;13321 -1;15073 -1;14\
    554 -1;15363 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03473 B10944.63;06996 B10944.88;08200 B10944.81;10920 B10944.89;11734 B10944.83;10921 B10944.6\
    6;11735 B10944.67;14285 B10944.70;14468 B10944.71;13321 B10944.90;14554 B10944.121;15070 B1094\
    4.91;15360 B10944.87;15073 B10944.74;15363 B10944.120;15679 B10944.78;15781 B10944.79"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-70829) 16777216, degreeTerms% "03467 1;0347\
    0 -1;09078 -1;13446 -1;10828 -1;14212 -1;10920 -1;14285 -1;11734 -1;14468 -1;13967 -1;1548\
    7 -1;14956 -1;15611 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03470 B10944.63;09078 B10944.92;10828 B10944.82;10920 B10944.89;11734 B10944.83;13446 B10944.6\
    8;14212 B10944.69;14285 B10944.70;14468 B10944.71;13967 B10944.93;14956 B10944.86;15070 B10944\
    .91;15360 B10944.87;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03467 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-477293) 67108864, degreeTerms% "03467 1;03468 \
    -1;12021 -1;13971 -1;13141 -1;14960 -1;13321 -1;15073 -1;14554 -1;15363 -1;13967 -1;15487 -1;1\
    4956 -1;15611 -1;15070 -1;15679 -1;15360 -1;15781 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03468 B10944.63;12021 B10944.94;13141 B10944.84;13321 B10944.90;14554 B10944.121;13967 B10944.\
    93;14956 B10944.86;15070 B10944.91;15360 B10944.87;13971 B10944.72;14960 B10944.73;15073 B1094\
    4.74;15363 B10944.120;15487 B10944.76;15611 B10944.77;15679 B10944.78;15781 B10944.79"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-110733) 16777216, degreeTerms% "09075 1;09\
    081 -1;17849 -1;19716 -1;19725 -1;21024 -1;22883 -1;26973 -1;26980 -1;30861 -1;23105 -1;27\
    175 -1;27190 -1;31141 -1;30703 -1;36955 -1;36962 -1;38008 -1;32575 -1;32816 -1;32837 -1;33\
    916 -1;38231 -1;38784 -1;38794 -1;39821 -1;38440 -1;39113 -1;39120 -1;39888 -1;40002 -1;40\
    194 -1;40199 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09081 B10944.0;17849 B10944.95;19716 B10944.2;19725 B10944.34;21024 B10944.4;22883 B10944\
      .50;26973 B10944.6;26980 B10944.36;30861 B10944.8;23105 B10944.58;27175 B10944.10;27190 \
      B10944.38;31141 B10944.12;30703 B10944.52;36955 B10944.14;36962 B10944.40;38008 B10944.1\
      6;32575 B10944.62;32816 B10944.18;32837 B10944.42;33916 B10944.20;38231 B10944.54;38784 \
      B10944.22;38794 B10944.44;39821 B10944.24;38440 B10944.60;39113 B10944.26;39120 B10944.4\
      6;39888 B10944.96;40002 B10944.56;40194 B10944.30;40199 B10944.48;40339 B10944.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-213619) 33554432, degreeTerms% "09075 1;09\
    080 -1;18584 -1;19716 -1;20405 -1;21024 -1;26488 -1;26973 -1;28992 -1;30861 -1;26811 -1;27\
    175 -1;30964 -1;31141 -1;36850 -1;36955 -1;37972 -1;38008 -1;28747 -1;32816 -1;29977 -1;33\
    916 -1;37169 -1;38784 -1;37535 -1;39821 -1;39022 -1;39113 -1;39851 -1;39888 -1;40089 -1;40\
    194 -1;40263 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09080 B10944.0;18584 B10944.1;19716 B10944.2;20405 B10944.3;21024 B10944.4;26488 B10944.5;2697\
    3 B10944.6;28992 B10944.7;30861 B10944.8;26811 B10944.9;27175 B10944.10;30964 B10944.11;31141 \
    B10944.12;36850 B10944.13;36955 B10944.14;37972 B10944.15;38008 B10944.16;28747 B10944.17;3281\
    6 B10944.18;29977 B10944.19;33916 B10944.20;37169 B10944.21;38784 B10944.22;37535 B10944.23;39\
    821 B10944.24;39022 B10944.25;39113 B10944.26;39851 B10944.97;39888 B10944.96;40089 B10944.29;\
    40194 B10944.30;40263 B10944.31;40339 B10944.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-127011) 67108864, degreeTerms% "09075 1;09\
    079 -1;18611 -1;19725 -1;20405 -1;21024 -1;26495 -1;26980 -1;28992 -1;30861 -1;26833 -1;27\
    190 -1;30964 -1;31141 -1;36859 -1;36962 -1;37972 -1;38008 -1;28765 -1;32837 -1;29977 -1;33\
    916 -1;37190 -1;38794 -1;37535 -1;39821 -1;39029 -1;39120 -1;39851 -1;39888 -1;40094 -1;40\
    199 -1;40263 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09079 B10944.0;18611 B10944.33;19725 B10944.34;20405 B10944.3;21024 B10944.4;26495 B10944\
      .35;26980 B10944.36;28992 B10944.7;30861 B10944.8;26833 B10944.37;27190 B10944.38;30964 \
      B10944.11;31141 B10944.12;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.1\
      6;28765 B10944.41;32837 B10944.42;29977 B10944.19;33916 B10944.20;37190 B10944.43;38794 \
      B10944.44;37535 B10944.23;39821 B10944.24;39029 B10944.45;39120 B10944.46;39851 B10944.9\
      7;39888 B10944.96;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-108525) 67108864, degreeTerms% "09075 1;09\
    078 -1;22520 -1;22883 -1;26488 -1;26973 -1;26495 -1;26980 -1;28992 -1;30861 -1;30359 -1;30\
    703 -1;36850 -1;36955 -1;36859 -1;36962 -1;37972 -1;38008 -1;37025 -1;38231 -1;37169 -1;38\
    784 -1;37190 -1;38794 -1;37535 -1;39821 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;40\
    199 -1;40263 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09078 B10944.0;22520 B10944.122;22883 B10944.50;26488 B10944.5;26973 B10944.6;26495 B10944.35;\
    26980 B10944.36;28992 B10944.7;30861 B10944.8;30359 B10944.51;30703 B10944.52;36850 B10944.13;\
    36955 B10944.14;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.16;37025 B10944.1\
    23;38231 B10944.54;37169 B10944.21;38784 B10944.22;37190 B10944.43;38794 B10944.44;37535 B1094\
    4.23;39821 B10944.24;39941 B10944.55;40002 B10944.56;40089 B10944.29;40194 B10944.30;40094 B10\
    944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-142823) 33554432, degreeTerms% "09075 1;09\
    077 -1;22599 -1;23105 -1;26811 -1;27175 -1;26833 -1;27190 -1;30964 -1;31141 -1;30359 -1;30\
    703 -1;36850 -1;36955 -1;36859 -1;36962 -1;37972 -1;38008 -1;38389 -1;38440 -1;39022 -1;39\
    113 -1;39029 -1;39120 -1;39851 -1;39888 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;40\
    199 -1;40263 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09077 B10944.0;22599 B10944.57;23105 B10944.58;26811 B10944.9;27175 B10944.10;26833 B10944.37;\
    27190 B10944.38;30964 B10944.11;31141 B10944.12;30359 B10944.51;30703 B10944.52;36850 B10944.1\
    3;36955 B10944.14;36859 B10944.39;36962 B10944.40;37972 B10944.15;38008 B10944.16;38389 B10944\
    .59;38440 B10944.60;39022 B10944.25;39113 B10944.26;39029 B10944.45;39120 B10944.46;39851 B109\
    44.97;39888 B10944.96;39941 B10944.55;40002 B10944.56;40089 B10944.29;40194 B10944.30;40094 B1\
    0944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09075 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-99321) 8388608, degreeTerms% "09075 1;0907\
    6 -1;28124 -1;32575 -1;28747 -1;32816 -1;28765 -1;32837 -1;29977 -1;33916 -1;37025 -1;3823\
    1 -1;37169 -1;38784 -1;37190 -1;38794 -1;37535 -1;39821 -1;38389 -1;38440 -1;39022 -1;3911\
    3 -1;39029 -1;39120 -1;39851 -1;39888 -1;39941 -1;40002 -1;40089 -1;40194 -1;40094 -1;4019\
    9 -1;40263 -1;40339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09076 B10944.0;28124 B10944.61;32575 B10944.62;28747 B10944.17;32816 B10944.18;28765 B109\
      44.41;32837 B10944.42;29977 B10944.19;33916 B10944.20;37025 B10944.123;38231 B10944.54;3\
      7169 B10944.21;38784 B10944.22;37190 B10944.43;38794 B10944.44;37535 B10944.23;39821 B10\
      944.24;38389 B10944.59;38440 B10944.60;39022 B10944.25;39113 B10944.26;39029 B10944.45;3\
      9120 B10944.46;39851 B10944.97;39888 B10944.96;39941 B10944.55;40002 B10944.56;40089 B10\
      944.29;40194 B10944.30;40094 B10944.47;40199 B10944.48;40263 B10944.31;40339 B10944.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-404569) 16777216, degreeTerms% "03483 1;03485 -\
    1;09087 -1;10870 -2;11741 -1;13452 -1;14225 -2;14473 -1;13977 -1;15000 -2;15375 -1;15493 -1;15\
    623 -2;15786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03485 B10944.63;09087 B10944.64;10870 B10944.65;10870 B10944.108;11741 B10944.67;13452 B10944.\
    68;14225 B10944.69;14225 B10944.70;14473 B10944.71;13977 B10944.72;15000 B10944.73;15000 B1094\
    4.110;15375 B10944.120;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1054531) 67108864, degreeTerms% "03483 1;03489 \
    -1;06932 -1;10870 -1;08211 -1;11741 -1;10868 -1;14225 -1;11740 -1;14473 -1;13166 -1;15000 -1;1\
    4570 -1;15375 -1;14996 -1;15623 -1;15372 -1;15786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03489 B10944.102;06932 B10944.80;08211 B10944.81;10868 B10944.82;11740 B10944.83;10870 B10944.\
    65;11741 B10944.67;14225 B10944.69;14473 B10944.71;13166 B10944.84;14570 B10944.121;14996 B109\
    44.86;15372 B10944.87;15000 B10944.73;15375 B10944.120;15623 B10944.77;15786 B10944.79"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1054531) 67108864, degreeTerms% "03483 1;03489 \
    -1;06932 -1;10870 -1;08211 -1;11741 -1;10868 -1;14225 -1;11740 -1;14473 -1;13166 -1;15000 -1;1\
    4570 -1;15375 -1;14996 -1;15623 -1;15372 -1;15786 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-599139) 67108864, degreeTerms% "03483 1;03486 -\
    1;09085 -1;13452 -1;10868 -2;14225 -2;11740 -1;14473 -1;13974 -1;15493 -1;14996 -2;15623 -2;15\
    372 -1;15786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03486 B10944.63;09085 B10944.92;10868 B10944.82;10868 B10944.103;11740 B10944.83;13452 B10944.\
    68;14225 B10944.69;14225 B10944.70;14473 B10944.71;13974 B10944.93;14996 B10944.86;14996 B1094\
    4.104;15372 B10944.87;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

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

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03483 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-149255) 8388608, degreeTerms% "03483 1;0348\
    4 -1;12027 -1;13977 -1;13166 -2;15000 -2;14570 -1;15375 -1;13974 -1;15493 -1;14996 -2;1562\
    3 -2;15372 -1;15786 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03484 B10944.63;12027 B10944.94;13166 B10944.84;13166 B10944.90;14570 B10944.121;13974 B10944.\
    93;14996 B10944.86;14996 B10944.104;15372 B10944.87;13977 B10944.72;15000 B10944.73;15000 B109\
    44.110;15375 B10944.120;15493 B10944.76;15623 B10944.77;15623 B10944.78;15786 B10944.79"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-374883) 16777216, degreeTerms% "09082 1;09087 -\
    1;17850 -1;19719 -2;21025 -1;22884 -1;26975 -2;30862 -1;23106 -1;27178 -2;31143 -1;30704 -1;36\
    957 -2;38009 -1;32576 -1;32819 -2;33917 -1;38232 -1;38786 -2;39822 -1;38442 -1;39115 -2;39890 \
    -1;40003 -1;40196 -2;40340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09087 B10944.0;17850 B10944.95;19719 B10944.2;19719 B10944.34;21025 B10944.4;22884 B10944\
      .50;26975 B10944.6;26975 B10944.36;30862 B10944.8;23106 B10944.58;27178 B10944.10;27178 \
      B10944.38;31143 B10944.12;30704 B10944.52;36957 B10944.14;36957 B10944.40;38009 B10944.1\
      6;32576 B10944.62;32819 B10944.18;32819 B10944.42;33917 B10944.20;38232 B10944.54;38786 \
      B10944.22;38786 B10944.44;39822 B10944.24;38442 B10944.60;39115 B10944.26;39115 B10944.4\
      6;39890 B10944.96;40003 B10944.56;40196 B10944.30;40196 B10944.48;40340 B10944.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-357489) 33554432, degreeTerms% "09082 1;09086 -\
    1;18590 -1;19719 -1;20407 -1;21025 -1;26492 -1;26975 -1;28993 -1;30862 -1;26815 -1;27178 -1;30\
    967 -1;31143 -1;36854 -1;36957 -1;37973 -1;38009 -1;28750 -1;32819 -1;29978 -1;33917 -1;37172 \
    -1;38786 -1;37536 -1;39822 -1;39024 -1;39115 -1;39853 -1;39890 -1;40091 -1;40196 -1;40264 -1;4\
    0340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09086 B10944.105;18590 B10944.1;19719 B10944.2;20407 B10944.3;21025 B10944.4;26492 B10944.5;26\
    975 B10944.6;28993 B10944.7;30862 B10944.8;26815 B10944.9;27178 B10944.10;30967 B10944.11;3114\
    3 B10944.12;36854 B10944.13;36957 B10944.14;37973 B10944.15;38009 B10944.16;28750 B10944.17;32\
    819 B10944.18;29978 B10944.19;33917 B10944.20;37172 B10944.21;38786 B10944.22;37536 B10944.23;\
    39822 B10944.24;39024 B10944.25;39115 B10944.26;39853 B10944.97;39890 B10944.96;40091 B10944.2\
    9;40196 B10944.30;40264 B10944.31;40340 B10944.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-357489) 33554432, degreeTerms% "09082 1;09086 -\
    1;18590 -1;19719 -1;20407 -1;21025 -1;26492 -1;26975 -1;28993 -1;30862 -1;26815 -1;27178 -1;30\
    967 -1;31143 -1;36854 -1;36957 -1;37973 -1;38009 -1;28750 -1;32819 -1;29978 -1;33917 -1;37172 \
    -1;38786 -1;37536 -1;39822 -1;39024 -1;39115 -1;39853 -1;39890 -1;40091 -1;40196 -1;40264 -1;4\
    0340 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-102849) 8388608, degreeTerms% "09082 1;0908\
    5 -1;22521 -1;22884 -1;26492 -2;26975 -2;28993 -1;30862 -1;30360 -1;30704 -1;36854 -2;3695\
    7 -2;37973 -1;38009 -1;37026 -1;38232 -1;37172 -2;38786 -2;37536 -1;39822 -1;39942 -1;4000\
    3 -1;40091 -2;40196 -2;40264 -1;40340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09085 B10944.0;22521 B10944.122;22884 B10944.50;26492 B10944.5;26975 B10944.6;26492 B1094\
      4.106;26975 B10944.36;28993 B10944.7;30862 B10944.8;30360 B10944.51;30704 B10944.52;3685\
      4 B10944.13;36957 B10944.14;36854 B10944.107;36957 B10944.40;37973 B10944.15;38009 B1094\
      4.16;37026 B10944.123;38232 B10944.54;37172 B10944.21;38786 B10944.22;37172 B10944.43;38\
      786 B10944.44;37536 B10944.23;39822 B10944.24;39942 B10944.55;40003 B10944.56;40091 B109\
      44.29;40196 B10944.30;40091 B10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (487373) 33554432, degreeTerms% "09082 1;09084 -\
    1;22600 -1;23106 -1;26815 -2;27178 -2;30967 -1;31143 -1;30360 -1;30704 -1;36854 -2;36957 -2;37\
    973 -1;38009 -1;38391 -1;38442 -1;39024 -2;39115 -2;39853 -1;39890 -1;39942 -1;40003 -1;40091 \
    -2;40196 -2;40264 -1;40340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09084 B10944.0;22600 B10944.57;23106 B10944.58;26815 B10944.9;27178 B10944.10;26815 B10944.37;\
    27178 B10944.38;30967 B10944.11;31143 B10944.12;30360 B10944.51;30704 B10944.52;36854 B10944.1\
    3;36957 B10944.14;36854 B10944.107;36957 B10944.40;37973 B10944.15;38009 B10944.16;38391 B1094\
    4.59;38442 B10944.60;39024 B10944.25;39115 B10944.26;39024 B10944.45;39115 B10944.46;39853 B10\
    944.97;39890 B10944.96;39942 B10944.55;40003 B10944.56;40091 B10944.29;40196 B10944.30;40091 B\
    10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1783, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09082 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-527107) 67108864, degreeTerms% "09082 1;09083 \
    -1;28125 -1;32576 -1;28750 -2;32819 -2;29978 -1;33917 -1;37026 -1;38232 -1;37172 -2;38786 -2;3\
    7536 -1;39822 -1;38391 -1;38442 -1;39024 -2;39115 -2;39853 -1;39890 -1;39942 -1;40003 -1;4009\
    1 -2;40196 -2;40264 -1;40340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09083 B10944.0;28125 B10944.61;32576 B10944.62;28750 B10944.17;32819 B10944.18;28750 B109\
      44.41;32819 B10944.42;29978 B10944.19;33917 B10944.20;37026 B10944.123;38232 B10944.54;3\
      7172 B10944.21;38786 B10944.22;37172 B10944.43;38786 B10944.44;37536 B10944.23;39822 B10\
      944.24;38391 B10944.59;38442 B10944.60;39024 B10944.25;39115 B10944.26;39024 B10944.45;3\
      9115 B10944.46;39853 B10944.97;39890 B10944.96;39942 B10944.55;40003 B10944.56;40091 B10\
      944.29;40196 B10944.30;40091 B10944.47;40196 B10944.48;40264 B10944.31;40340 B10944.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01783.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-354591) 8388608, degreeTerms% "03219 1;03220 -\
    1;09093 -1;11201 -2;11825 -1;12834 -1;14723 -2;15486 -1;12964 -1;14860 -2;15507 -1;14494 -1;15\
    199 -2;15678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03220 B10944.124;09093 B10944.125;12834 B10944.126;12964 B10944.127;14494 B10944.128;11201 B10\
    944.129;14723 B10944.130;14860 B10944.131;15199 B10944.132;11201 B10944.133;14723 B10944.134;1\
    4860 B10944.135;15199 B10944.136;11825 B10944.137;15486 B10944.138;15507 B10944.139;15678 B109\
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
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-785275) 33554432, degreeTerms% "03219 1;03222 \
    -1;08467 -1;11201 -1;11069 -1;11825 -1;10532 -1;14723 -1;13934 -1;15486 -1;10721 -1;14860 -1;1\
    4007 -1;15507 -1;11578 -1;15199 -1;14375 -1;15678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03222 B10944.141;08467 B10944.142;10532 B10944.143;10721 B10944.144;11578 B10944.145;11069 B10\
    944.146;13934 B10944.147;14007 B10944.148;14375 B10944.149;11201 B10944.129;14723 B10944.130;1\
    4860 B10944.131;15199 B10944.132;11825 B10944.137;15486 B10944.138;15507 B10944.139;15678 B109\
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

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-785275) 33554432, degreeTerms% "03219 1;03222 \
    -1;08467 -1;11201 -1;11069 -1;11825 -1;10532 -1;14723 -1;13934 -1;15486 -1;10721 -1;14860 -1;1\
    4007 -1;15507 -1;11578 -1;15199 -1;14375 -1;15678 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03219 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-734199) 33554432, degreeTerms% "03219 1;03230 \
    -1;06712 -1;12834 -1;10532 -2;14723 -2;13934 -1;15486 -1;08109 -1;14494 -1;11578 -2;15199 -2;1\
    4375 -1;15678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03230 B10944.124;06712 B10944.150;08109 B10944.151;10532 B10944.143;11578 B10944.145;10532 B10\
    944.152;11578 B10944.153;13934 B10944.147;14375 B10944.149;12834 B10944.126;14494 B10944.128;1\
    4723 B10944.130;15199 B10944.132;14723 B10944.134;15199 B10944.136;15486 B10944.138;15678 B109\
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

end EN.Certificate.ReplayDegreeRows.Rows10992
end
end
