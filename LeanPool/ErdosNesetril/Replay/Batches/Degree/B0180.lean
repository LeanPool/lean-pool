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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008



public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows11136
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask01791
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows11712
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P049

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0180 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03692 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1336839) 67108864, degreeTerms% "03692 1;03693 \
    -1;12220 -1;14201 -1;14167 -2;15336 -2;15286 -1;15731 -1;14371 -1;15564 -1;15591 -2;15860 -2;1\
    5830 -1;15909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03693 B11520.0;12220 B11520.1;14167 B11520.2;14167 B11520.3;15286 B11520.4;14201 B11520.5;1533\
    6 B11520.6;15336 B11520.7;15731 B11520.8;14371 B11520.9;15591 B11520.10;15591 B11520.11;15830 \
    B11520.12;15564 B11520.13;15860 B11520.14;15860 B11520.15;15909 B11520.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-371205) 67108864, degreeTerms% "09419 1;09424 -\
    1;17905 -1;19865 -2;21078 -1;23125 -1;27253 -2;31261 -1;23143 -1;27263 -2;31268 -1;30719 -1;36\
    995 -2;38117 -1;34850 -1;35430 -2;36120 -1;38688 -1;39741 -2;40296 -1;38695 -1;39751 -2;40304 \
    -1;40527 -1;40795 -2;40887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09424 B11520.17;17905 B11520.18;19865 B11520.19;19865 B11520.20;21078 B11520.21;23125 B11520.2\
    2;27253 B11520.23;27253 B11520.24;31261 B11520.25;23143 B11520.26;27263 B11520.27;27263 B11520\
    .28;31268 B11520.29;30719 B11520.30;36995 B11520.31;36995 B11520.32;38117 B11520.33;34850 B115\
    20.34;35430 B11520.35;35430 B11520.36;36120 B11520.37;38688 B11520.38;39741 B11520.39;39741 B1\
    1520.40;40296 B11520.41;38695 B11520.42;39751 B11520.43;39751 B11520.44;40304 B11520.45;40527 \
    B11520.46;40795 B11520.47;40795 B11520.48;40887 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (6373) 8388608, degreeTerms% "09419 1;09423 -1;19\
    364 -1;19865 -1;21007 -1;21078 -1;26922 -1;27253 -1;31111 -1;31261 -1;26941 -1;27263 -1;31118 \
    -1;31268 -1;36924 -1;36995 -1;38078 -1;38117 -1;35230 -1;35430 -1;35978 -1;36120 -1;39636 -1;3\
    9741 -1;40220 -1;40296 -1;39646 -1;39751 -1;40228 -1;40304 -1;40719 -1;40795 -1;40851 -1;4088\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09423 B11520.50;19364 B11520.51;19865 B11520.19;21007 B11520.52;21078 B11520.21;26922 B11520.5\
    3;27253 B11520.23;31111 B11520.54;31261 B11520.25;26941 B11520.55;27263 B11520.27;31118 B11520\
    .56;31268 B11520.29;36924 B11520.57;36995 B11520.31;38078 B11520.58;38117 B11520.33;35230 B115\
    20.59;35430 B11520.35;35978 B11520.60;36120 B11520.37;39636 B11520.61;39741 B11520.39;40220 B1\
    1520.62;40296 B11520.41;39646 B11520.63;39751 B11520.43;40228 B11520.64;40304 B11520.45;40719 \
    B11520.65;40795 B11520.47;40851 B11520.66;40887 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (6373) 8388608, degreeTerms% "09419 1;09423 -1;19\
    364 -1;19865 -1;21007 -1;21078 -1;26922 -1;27253 -1;31111 -1;31261 -1;26941 -1;27263 -1;31118 \
    -1;31268 -1;36924 -1;36995 -1;38078 -1;38117 -1;35230 -1;35430 -1;35978 -1;36120 -1;39636 -1;3\
    9741 -1;40220 -1;40296 -1;39646 -1;39751 -1;40228 -1;40304 -1;40719 -1;40795 -1;40851 -1;4088\
    7 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (204595) 33554432, degreeTerms% "09419 1;0942\
    2 -1;22618 -1;23125 -1;26922 -2;27253 -2;31111 -1;31261 -1;30374 -1;30719 -1;36924 -2;3699\
    5 -2;38078 -1;38117 -1;38627 -1;38688 -1;39636 -2;39741 -2;40220 -1;40296 -1;40481 -1;4052\
    7 -1;40719 -2;40795 -2;40851 -1;40887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09422 B11520.17;22618 B11520.67;23125 B11520.22;26922 B11520.53;27253 B11520.23;26922 B11520.6\
    8;27253 B11520.24;31111 B11520.54;31261 B11520.25;30374 B11520.69;30719 B11520.30;36924 B11520\
    .57;36995 B11520.31;36924 B11520.70;36995 B11520.32;38078 B11520.58;38117 B11520.33;38627 B115\
    20.71;38688 B11520.38;39636 B11520.61;39741 B11520.39;39636 B11520.72;39741 B11520.40;40220 B1\
    1520.62;40296 B11520.41;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 \
    B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-101097) 67108864, degreeTerms% "09419 1;09421 -\
    1;22634 -1;23143 -1;26941 -2;27263 -2;31118 -1;31268 -1;30374 -1;30719 -1;36924 -2;36995 -2;38\
    078 -1;38117 -1;38634 -1;38695 -1;39646 -2;39751 -2;40228 -1;40304 -1;40481 -1;40527 -1;40719 \
    -2;40795 -2;40851 -1;40887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09421 B11520.17;22634 B11520.75;23143 B11520.26;26941 B11520.55;27263 B11520.27;26941 B11520.7\
    6;27263 B11520.28;31118 B11520.56;31268 B11520.29;30374 B11520.69;30719 B11520.30;36924 B11520\
    .57;36995 B11520.31;36924 B11520.70;36995 B11520.32;38078 B11520.58;38117 B11520.33;38634 B115\
    20.77;38695 B11520.42;39646 B11520.63;39751 B11520.43;39646 B11520.78;39751 B11520.44;40228 B1\
    1520.64;40304 B11520.45;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 \
    B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09419 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1245843) 67108864, degreeTerms% "09419 1;09420 \
    -1;34765 -1;34850 -1;35230 -2;35430 -2;35978 -1;36120 -1;38627 -1;38688 -1;39636 -2;39741 -2;4\
    0220 -1;40296 -1;38634 -1;38695 -1;39646 -2;39751 -2;40228 -1;40304 -1;40481 -1;40527 -1;4071\
    9 -2;40795 -2;40851 -1;40887 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09420 B11520.17;34765 B11520.79;34850 B11520.34;35230 B11520.59;35430 B11520.35;35230 B11520.8\
    0;35430 B11520.36;35978 B11520.60;36120 B11520.37;38627 B11520.71;38688 B11520.38;39636 B11520\
    .61;39741 B11520.39;39636 B11520.72;39741 B11520.40;40220 B11520.62;40296 B11520.41;38634 B115\
    20.77;38695 B11520.42;39646 B11520.63;39751 B11520.43;39646 B11520.78;39751 B11520.44;40228 B1\
    1520.64;40304 B11520.45;40481 B11520.73;40527 B11520.46;40719 B11520.65;40795 B11520.47;40719 \
    B11520.74;40795 B11520.48;40851 B11520.66;40887 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-27129) 2097152, degreeTerms% "03740 1;03744 -1;\
    09431 -1;11705 -1;11724 -1;11937 -1;14082 -1;15319 -1;15344 -1;15760 -1;14208 -1;15376 -1;1540\
    1 -1;15788 -1;15539 -1;15852 -1;15867 -1;15924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03744 B11520.0;09431 B11520.81;11705 B11520.82;11724 B11520.83;11937 B11520.84;14082 B115\
      20.85;15319 B11520.86;15344 B11520.87;15760 B11520.88;14208 B11520.3;15376 B11520.89;154\
      01 B11520.90;15788 B11520.8;15539 B11520.11;15852 B11520.12;15867 B11520.91;15924 B11520\
      .16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-197997) 33554432, degreeTerms% "03740 1;03745 -\
    1;09430 -1;11705 -1;11722 -1;11937 -1;14080 -1;15319 -1;15341 -1;15760 -1;14206 -1;15376 -1;15\
    398 -1;15788 -1;15536 -1;15852 -1;15863 -1;15924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03745 B11520.0;09430 B11520.17;11705 B11520.82;11722 B11520.92;11937 B11520.84;14080 B115\
      20.93;15319 B11520.86;15341 B11520.94;15760 B11520.88;14206 B11520.2;15376 B11520.89;153\
      98 B11520.95;15788 B11520.8;15536 B11520.10;15852 B11520.12;15863 B11520.96;15924 B11520\
      .16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-392159) 33554432, degreeTerms% "03740 1;03743 -\
    1;09485 -1;11724 -1;11722 -1;11937 -1;14251 -1;15344 -1;15341 -1;15760 -1;14324 -1;15401 -1;15\
    398 -1;15788 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03743 B11520.0;09485 B11520.97;11722 B11520.92;11724 B11520.83;11937 B11520.84;14251 B115\
      20.98;15341 B11520.94;15344 B11520.87;15760 B11520.88;14324 B11520.5;15398 B11520.95;154\
      01 B11520.90;15788 B11520.8;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11520\
      .16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-633049) 67108864, degreeTerms% "03740 1;03742 \
    -1;12147 -1;14082 -1;14080 -1;15319 -1;14251 -1;15344 -1;15341 -1;15760 -1;14336 -1;15539 -1;1\
    5536 -1;15852 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03742 B11520.0;12147 B11520.99;14080 B11520.93;14082 B11520.85;15319 B11520.86;14251 B115\
      20.98;15341 B11520.94;15344 B11520.87;15760 B11520.88;14336 B11520.100;15536 B11520.10;1\
      5539 B11520.11;15852 B11520.12;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11\
      520.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03740 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-802159) 67108864, degreeTerms% "03740 1;03741 \
    -1;12233 -1;14208 -1;14206 -1;15376 -1;14324 -1;15401 -1;15398 -1;15788 -1;14336 -1;15539 -1;1\
    5536 -1;15852 -1;15641 -1;15867 -1;15863 -1;15924 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03741 B11520.0;12233 B11520.1;14206 B11520.2;14208 B11520.3;15376 B11520.89;14324 B11520.5;153\
    98 B11520.95;15401 B11520.90;15788 B11520.8;14336 B11520.100;15536 B11520.10;15539 B11520.11;1\
    5852 B11520.12;15641 B11520.13;15863 B11520.96;15867 B11520.91;15924 B11520.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-107331) 33554432, degreeTerms% "09425 1;09\
    431 -1;17906 -1;19866 -1;19869 -1;21079 -1;23123 -1;27252 -1;27256 -1;31262 -1;23144 -1;27\
    264 -1;27268 -1;31270 -1;30715 -1;36993 -1;36996 -1;38118 -1;34851 -1;35432 -1;35434 -1;36\
    122 -1;38689 -1;39742 -1;39744 -1;40297 -1;38697 -1;39753 -1;39755 -1;40306 -1;40528 -1;40\
    796 -1;40798 -1;40888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09431 B11520.17;17906 B11520.18;19866 B11520.19;19869 B11520.20;21079 B11520.21;23123 B11520.2\
    2;27252 B11520.23;27256 B11520.24;31262 B11520.25;23144 B11520.26;27264 B11520.27;27268 B11520\
    .28;31270 B11520.29;30715 B11520.30;36993 B11520.31;36996 B11520.32;38118 B11520.33;34851 B115\
    20.34;35432 B11520.35;35434 B11520.36;36122 B11520.37;38689 B11520.38;39742 B11520.39;39744 B1\
    1520.40;40297 B11520.41;38697 B11520.42;39753 B11520.43;39755 B11520.44;40306 B11520.45;40528 \
    B11520.46;40796 B11520.47;40798 B11520.48;40888 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (327021) 67108864, degreeTerms% "09425 1;09430 -\
    1;19370 -1;19866 -1;21008 -1;21079 -1;26921 -1;27252 -1;31112 -1;31262 -1;26942 -1;27264 -1;31\
    121 -1;31270 -1;36922 -1;36993 -1;38080 -1;38118 -1;35241 -1;35432 -1;35980 -1;36122 -1;39637 \
    -1;39742 -1;40221 -1;40297 -1;39648 -1;39753 -1;40230 -1;40306 -1;40720 -1;40796 -1;40852 -1;4\
    0888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09430 B11520.17;19370 B11520.101;19866 B11520.19;21008 B11520.52;21079 B11520.21;26921 B11520.\
    53;27252 B11520.23;31112 B11520.54;31262 B11520.25;26942 B11520.55;27264 B11520.27;31121 B1152\
    0.56;31270 B11520.29;36922 B11520.57;36993 B11520.31;38080 B11520.58;38118 B11520.33;35241 B11\
    520.102;35432 B11520.35;35980 B11520.60;36122 B11520.37;39637 B11520.61;39742 B11520.39;40221 \
    B11520.62;40297 B11520.41;39648 B11520.63;39753 B11520.43;40230 B11520.64;40306 B11520.45;4072\
    0 B11520.65;40796 B11520.47;40852 B11520.66;40888 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-334713) 33554432, degreeTerms% "09425 1;09\
    429 -1;19373 -1;19869 -1;21008 -1;21079 -1;26925 -1;27256 -1;31112 -1;31262 -1;26946 -1;27\
    268 -1;31121 -1;31270 -1;36926 -1;36996 -1;38080 -1;38118 -1;35243 -1;35434 -1;35980 -1;36\
    122 -1;39639 -1;39744 -1;40221 -1;40297 -1;39650 -1;39755 -1;40230 -1;40306 -1;40722 -1;40\
    798 -1;40852 -1;40888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09429 B11520.17;19373 B11520.103;19869 B11520.20;21008 B11520.52;21079 B11520.21;26925 B11520.\
    68;27256 B11520.24;31112 B11520.54;31262 B11520.25;26946 B11520.76;27268 B11520.28;31121 B1152\
    0.56;31270 B11520.29;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;35243 B11\
    520.104;35434 B11520.36;35980 B11520.60;36122 B11520.37;39639 B11520.72;39744 B11520.40;40221 \
    B11520.62;40297 B11520.41;39650 B11520.78;39755 B11520.44;40230 B11520.64;40306 B11520.45;4072\
    2 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-8005) 16777216, degreeTerms% "09425 1;0942\
    8 -1;22616 -1;23123 -1;26921 -1;27252 -1;26925 -1;27256 -1;31112 -1;31262 -1;30370 -1;3071\
    5 -1;36922 -1;36993 -1;36926 -1;36996 -1;38080 -1;38118 -1;38628 -1;38689 -1;39637 -1;3974\
    2 -1;39639 -1;39744 -1;40221 -1;40297 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;4079\
    8 -1;40852 -1;40888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09428 B11520.17;22616 B11520.67;23123 B11520.22;26921 B11520.53;27252 B11520.23;26925 B11520.6\
    8;27256 B11520.24;31112 B11520.54;31262 B11520.25;30370 B11520.69;30715 B11520.30;36922 B11520\
    .57;36993 B11520.31;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;38628 B115\
    20.71;38689 B11520.38;39637 B11520.61;39742 B11520.39;39639 B11520.72;39744 B11520.40;40221 B1\
    1520.62;40297 B11520.41;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;40722 \
    B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (303289) 67108864, degreeTerms% "09425 1;0942\
    7 -1;22635 -1;23144 -1;26942 -1;27264 -1;26946 -1;27268 -1;31121 -1;31270 -1;30370 -1;3071\
    5 -1;36922 -1;36993 -1;36926 -1;36996 -1;38080 -1;38118 -1;38636 -1;38697 -1;39648 -1;3975\
    3 -1;39650 -1;39755 -1;40230 -1;40306 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;4079\
    8 -1;40852 -1;40888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09427 B11520.17;22635 B11520.75;23144 B11520.26;26942 B11520.55;27264 B11520.27;26946 B11520.7\
    6;27268 B11520.28;31121 B11520.56;31270 B11520.29;30370 B11520.69;30715 B11520.30;36922 B11520\
    .57;36993 B11520.31;36926 B11520.70;36996 B11520.32;38080 B11520.58;38118 B11520.33;38636 B115\
    20.77;38697 B11520.42;39648 B11520.63;39753 B11520.43;39650 B11520.78;39755 B11520.44;40230 B1\
    1520.64;40306 B11520.45;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;40722 \
    B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09425 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (287519) 67108864, degreeTerms% "09425 1;0942\
    6 -1;34766 -1;34851 -1;35241 -1;35432 -1;35243 -1;35434 -1;35980 -1;36122 -1;38628 -1;3868\
    9 -1;39637 -1;39742 -1;39639 -1;39744 -1;40221 -1;40297 -1;38636 -1;38697 -1;39648 -1;3975\
    3 -1;39650 -1;39755 -1;40230 -1;40306 -1;40482 -1;40528 -1;40720 -1;40796 -1;40722 -1;4079\
    8 -1;40852 -1;40888 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09426 B11520.17;34766 B11520.79;34851 B11520.34;35241 B11520.102;35432 B11520.35;35243 B11520.\
    104;35434 B11520.36;35980 B11520.60;36122 B11520.37;38628 B11520.71;38689 B11520.38;39637 B115\
    20.61;39742 B11520.39;39639 B11520.72;39744 B11520.40;40221 B11520.62;40297 B11520.41;38636 B1\
    1520.77;38697 B11520.42;39648 B11520.63;39753 B11520.43;39650 B11520.78;39755 B11520.44;40230 \
    B11520.64;40306 B11520.45;40482 B11520.73;40528 B11520.46;40720 B11520.65;40796 B11520.47;4072\
    2 B11520.74;40798 B11520.48;40852 B11520.66;40888 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1048723) 16777216, degreeTerms% "03753 1;03757 \
    -1;09438 -1;11710 -1;11731 -1;11942 -1;14101 -1;15330 -1;15358 -1;15772 -1;14189 -1;15329 -1;1\
    5387 -1;15771 -1;15552 -1;15856 -1;15874 -1;15928 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03757 B11520.0;09438 B11520.105;11710 B11520.82;11731 B11520.106;11942 B11520.84;14189 B11520.\
    85;15329 B11520.86;15387 B11520.87;15771 B11520.88;14101 B11520.3;15330 B11520.107;15358 B1152\
    0.90;15772 B11520.108;15552 B11520.109;15856 B11520.12;15874 B11520.110;15928 B11520.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-141225) 33554432, degreeTerms% "03753 1;03758 -\
    1;09437 -1;11710 -1;11729 -1;11942 -1;14187 -1;15330 -1;15384 -1;15772 -1;14099 -1;15329 -1;15\
    355 -1;15771 -1;15549 -1;15856 -1;15870 -1;15928 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03758 B11520.0;09437 B11520.17;11710 B11520.82;11729 B11520.92;11942 B11520.84;14099 B115\
      20.93;15329 B11520.86;15355 B11520.94;15771 B11520.88;14187 B11520.2;15330 B11520.107;15\
      384 B11520.95;15772 B11520.108;15549 B11520.10;15856 B11520.12;15870 B11520.96;15928 B11\
      520.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-597989) 67108864, degreeTerms% "03753 1;03756 -\
    1;09490 -1;11731 -1;11729 -1;11942 -1;14279 -1;15358 -1;15384 -1;15772 -1;14278 -1;15387 -1;15\
    355 -1;15771 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03756 B11520.0;09490 B11520.97;11729 B11520.92;11731 B11520.106;11942 B11520.84;14278 B11520.9\
    8;15355 B11520.94;15387 B11520.87;15771 B11520.88;14279 B11520.111;15384 B11520.95;15358 B1152\
    0.90;15772 B11520.108;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B11520.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-10073425) 67108864, degreeTerms% "03753 1;0\
    3754 -1;12179 -1;14101 -1;14187 -1;15330 -1;14279 -1;15358 -1;15384 -1;15772 -1;14353 -1;1\
    5552 -1;15549 -1;15856 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03754 B11520.0;12179 B11520.112;14187 B11520.2;14101 B11520.3;15330 B11520.107;14279 B11520.11\
    1;15384 B11520.95;15358 B11520.90;15772 B11520.108;14353 B11520.100;15549 B11520.10;15552 B115\
    20.109;15856 B11520.12;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B11520.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03753 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-503541) 67108864, degreeTerms% "03753 1;03755 -\
    1;12178 -1;14189 -1;14099 -1;15329 -1;14278 -1;15387 -1;15355 -1;15771 -1;14353 -1;15552 -1;15\
    549 -1;15856 -1;15660 -1;15874 -1;15870 -1;15928 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03755 B11520.0;12178 B11520.99;14099 B11520.93;14189 B11520.85;15329 B11520.86;14278 B115\
      20.98;15355 B11520.94;15387 B11520.87;15771 B11520.88;14353 B11520.100;15549 B11520.10;1\
      5552 B11520.109;15856 B11520.12;15660 B11520.13;15870 B11520.96;15874 B11520.110;15928 B\
      11520.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-570435) 67108864, degreeTerms% "09432 1;09438 -\
    1;17907 -1;19867 -1;19870 -1;21080 -1;23126 -1;27254 -1;27258 -1;31264 -1;23141 -1;27262 -1;27\
    266 -1;31269 -1;30717 -1;36994 -1;36997 -1;38119 -1;34852 -1;35433 -1;35435 -1;36123 -1;38690 \
    -1;39743 -1;39745 -1;40298 -1;38696 -1;39752 -1;39754 -1;40305 -1;40529 -1;40797 -1;40799 -1;4\
    0889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09438 B11520.17;17907 B11520.18;19867 B11520.19;19870 B11520.20;21080 B11520.21;23126 B11520.2\
    2;27254 B11520.23;27258 B11520.24;31264 B11520.25;23141 B11520.26;27262 B11520.27;27266 B11520\
    .28;31269 B11520.29;30717 B11520.30;36994 B11520.31;36997 B11520.32;38119 B11520.33;34852 B115\
    20.34;35433 B11520.35;35435 B11520.36;36123 B11520.37;38690 B11520.38;39743 B11520.39;39745 B1\
    1520.40;40298 B11520.41;38696 B11520.42;39752 B11520.43;39754 B11520.44;40305 B11520.45;40529 \
    B11520.46;40797 B11520.47;40799 B11520.48;40889 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-182029) 8388608, degreeTerms% "09432 1;0943\
    7 -1;19371 -1;19867 -1;21009 -1;21080 -1;26923 -1;27254 -1;31114 -1;31264 -1;26940 -1;2726\
    2 -1;31119 -1;31269 -1;36923 -1;36994 -1;38081 -1;38119 -1;35242 -1;35433 -1;35981 -1;3612\
    3 -1;39638 -1;39743 -1;40222 -1;40298 -1;39647 -1;39752 -1;40229 -1;40305 -1;40721 -1;4079\
    7 -1;40853 -1;40889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09437 B11520.17;19371 B11520.101;19867 B11520.19;21009 B11520.52;21080 B11520.21;26923 B11520.\
    53;27254 B11520.23;31114 B11520.54;31264 B11520.25;26940 B11520.55;27262 B11520.27;31119 B1152\
    0.56;31269 B11520.29;36923 B11520.57;36994 B11520.31;38081 B11520.58;38119 B11520.33;35242 B11\
    520.102;35433 B11520.35;35981 B11520.60;36123 B11520.37;39638 B11520.61;39743 B11520.39;40222 \
    B11520.62;40298 B11520.41;39647 B11520.63;39752 B11520.43;40229 B11520.64;40305 B11520.45;4072\
    1 B11520.65;40797 B11520.47;40853 B11520.66;40889 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1215539) 67108864, degreeTerms% "09432 1;09\
    436 -1;19374 -1;19870 -1;21009 -1;21080 -1;26927 -1;27258 -1;31114 -1;31264 -1;26944 -1;27\
    266 -1;31119 -1;31269 -1;36928 -1;36997 -1;38081 -1;38119 -1;35244 -1;35435 -1;35981 -1;36\
    123 -1;39640 -1;39745 -1;40222 -1;40298 -1;39649 -1;39754 -1;40229 -1;40305 -1;40723 -1;40\
    799 -1;40853 -1;40889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09436 B11520.17;19374 B11520.103;19870 B11520.20;21009 B11520.52;21080 B11520.21;26927 B11520.\
    68;27258 B11520.24;31114 B11520.54;31264 B11520.25;26944 B11520.76;27266 B11520.28;31119 B1152\
    0.56;31269 B11520.29;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;35244 B11\
    520.104;35435 B11520.36;35981 B11520.60;36123 B11520.37;39640 B11520.72;39745 B11520.40;40222 \
    B11520.62;40298 B11520.41;39649 B11520.78;39754 B11520.44;40229 B11520.64;40305 B11520.45;4072\
    3 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-260365) 16777216, degreeTerms% "09432 1;09\
    435 -1;22619 -1;23126 -1;26923 -1;27254 -1;26927 -1;27258 -1;31114 -1;31264 -1;30372 -1;30\
    717 -1;36923 -1;36994 -1;36928 -1;36997 -1;38081 -1;38119 -1;38629 -1;38690 -1;39638 -1;39\
    743 -1;39640 -1;39745 -1;40222 -1;40298 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40\
    799 -1;40853 -1;40889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09435 B11520.17;22619 B11520.67;23126 B11520.22;26923 B11520.53;27254 B11520.23;26927 B11520.6\
    8;27258 B11520.24;31114 B11520.54;31264 B11520.25;30372 B11520.69;30717 B11520.30;36923 B11520\
    .57;36994 B11520.31;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;38629 B115\
    20.71;38690 B11520.38;39638 B11520.61;39743 B11520.39;39640 B11520.72;39745 B11520.40;40222 B1\
    1520.62;40298 B11520.41;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;40723 \
    B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-123087) 33554432, degreeTerms% "09432 1;09\
    434 -1;22632 -1;23141 -1;26940 -1;27262 -1;26944 -1;27266 -1;31119 -1;31269 -1;30372 -1;30\
    717 -1;36923 -1;36994 -1;36928 -1;36997 -1;38081 -1;38119 -1;38635 -1;38696 -1;39647 -1;39\
    752 -1;39649 -1;39754 -1;40229 -1;40305 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40\
    799 -1;40853 -1;40889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09434 B11520.17;22632 B11520.75;23141 B11520.26;26940 B11520.55;27262 B11520.27;26944 B11520.7\
    6;27266 B11520.28;31119 B11520.56;31269 B11520.29;30372 B11520.69;30717 B11520.30;36923 B11520\
    .57;36994 B11520.31;36928 B11520.70;36997 B11520.32;38081 B11520.58;38119 B11520.33;38635 B115\
    20.77;38696 B11520.42;39647 B11520.63;39752 B11520.43;39649 B11520.78;39754 B11520.44;40229 B1\
    1520.64;40305 B11520.45;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;40723 \
    B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09432 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1833) 8388608, degreeTerms% "09432 1;09433 \
    -1;34767 -1;34852 -1;35242 -1;35433 -1;35244 -1;35435 -1;35981 -1;36123 -1;38629 -1;38690 \
    -1;39638 -1;39743 -1;39640 -1;39745 -1;40222 -1;40298 -1;38635 -1;38696 -1;39647 -1;39752 \
    -1;39649 -1;39754 -1;40229 -1;40305 -1;40483 -1;40529 -1;40721 -1;40797 -1;40723 -1;40799 \
    -1;40853 -1;40889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09433 B11520.17;34767 B11520.79;34852 B11520.34;35242 B11520.102;35433 B11520.35;35244 B11520.\
    104;35435 B11520.36;35981 B11520.60;36123 B11520.37;38629 B11520.71;38690 B11520.38;39638 B115\
    20.61;39743 B11520.39;39640 B11520.72;39745 B11520.40;40222 B11520.62;40298 B11520.41;38635 B1\
    1520.77;38696 B11520.42;39647 B11520.63;39752 B11520.43;39649 B11520.78;39754 B11520.44;40229 \
    B11520.64;40305 B11520.45;40483 B11520.73;40529 B11520.46;40721 B11520.65;40797 B11520.47;4072\
    3 B11520.74;40799 B11520.48;40853 B11520.66;40889 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-214911) 8388608, degreeTerms% "09439 1;09443 -\
    1;17908 -1;19877 -2;21081 -1;23151 -2;27269 -4;31272 -2;30733 -1;36998 -2;38120 -1;34842 -1;35\
    421 -2;36112 -1;38698 -2;39756 -4;40307 -2;40530 -1;40800 -2;40890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09443 B11520.17;17908 B11520.18;19877 B11520.19;19877 B11520.20;21081 B11520.21;23151 B11520.2\
    2;27269 B11520.113;27269 B11520.114;31272 B11520.25;23151 B11520.26;27269 B11520.115;27269 B11\
    520.116;31272 B11520.29;30733 B11520.30;36998 B11520.31;36998 B11520.32;38120 B11520.33;34842 \
    B11520.34;35421 B11520.35;35421 B11520.36;36112 B11520.37;38698 B11520.38;39756 B11520.39;3975\
    6 B11520.40;40307 B11520.41;38698 B11520.42;39756 B11520.43;39756 B11520.44;40307 B11520.45;40\
    530 B11520.46;40800 B11520.47;40800 B11520.48;40890 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-415905) 16777216, degreeTerms% "09439 1;09442 \
    -1;19375 -1;19877 -1;21011 -1;21081 -1;26947 -2;27269 -2;31123 -2;31272 -2;36937 -1;36998 -1;3\
    8084 -1;38120 -1;35233 -1;35421 -1;35970 -1;36112 -1;39651 -2;39756 -2;40231 -2;40307 -2;4072\
    4 -1;40800 -1;40854 -1;40890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09442 B11520.50;19375 B11520.101;19877 B11520.19;21011 B11520.52;21081 B11520.21;26947 B11520.\
    53;27269 B11520.113;31123 B11520.54;31272 B11520.25;26947 B11520.55;27269 B11520.115;31123 B11\
    520.56;31272 B11520.29;36937 B11520.57;36998 B11520.31;38084 B11520.58;38120 B11520.33;35233 B\
    11520.102;35421 B11520.35;35970 B11520.60;36112 B11520.37;39651 B11520.61;39756 B11520.39;4023\
    1 B11520.62;40307 B11520.41;39651 B11520.63;39756 B11520.43;40231 B11520.64;40307 B11520.45;40\
    724 B11520.65;40800 B11520.47;40854 B11520.66;40890 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-415905) 16777216, degreeTerms% "09439 1;09442 \
    -1;19375 -1;19877 -1;21011 -1;21081 -1;26947 -2;27269 -2;31123 -2;31272 -2;36937 -1;36998 -1;3\
    8084 -1;38120 -1;35233 -1;35421 -1;35970 -1;36112 -1;39651 -2;39756 -2;40231 -2;40307 -2;4072\
    4 -1;40800 -1;40854 -1;40890 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows11536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2598267) 67108864, degreeTerms% "09439 1;09441 \
    -1;22636 -1;23151 -1;26947 -2;27269 -2;31123 -1;31272 -1;30382 -1;30733 -1;36937 -2;36998 -2;3\
    8084 -1;38120 -1;38637 -1;38698 -1;39651 -2;39756 -2;40231 -1;40307 -1;40484 -1;40530 -1;4072\
    4 -2;40800 -2;40854 -1;40890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09441 B11520.117;22636 B11520.67;23151 B11520.22;26947 B11520.53;27269 B11520.113;26947 B11520\
    .68;27269 B11520.114;31123 B11520.54;31272 B11520.25;30382 B11520.69;30733 B11520.30;36937 B11\
    520.57;36998 B11520.31;36937 B11520.70;36998 B11520.32;38084 B11520.58;38120 B11520.33;38637 B\
    11520.71;38698 B11520.38;39651 B11520.61;39756 B11520.39;39651 B11520.72;39756 B11520.40;4023\
    1 B11520.62;40307 B11520.41;40484 B11520.73;40530 B11520.46;40724 B11520.65;40800 B11520.47;40\
    724 B11520.74;40800 B11520.48;40854 B11520.66;40890 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2598267) 67108864, degreeTerms% "09439 1;09441 \
    -1;22636 -1;23151 -1;26947 -2;27269 -2;31123 -1;31272 -1;30382 -1;30733 -1;36937 -2;36998 -2;3\
    8084 -1;38120 -1;38637 -1;38698 -1;39651 -2;39756 -2;40231 -1;40307 -1;40484 -1;40530 -1;4072\
    4 -2;40800 -2;40854 -1;40890 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09439 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2049353) 67108864, degreeTerms% "09439 1;09440 \
    -1;34758 -1;34842 -1;35233 -2;35421 -2;35970 -1;36112 -1;38637 -2;38698 -2;39651 -4;39756 -4;4\
    0231 -2;40307 -2;40484 -1;40530 -1;40724 -2;40800 -2;40854 -1;40890 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09440 B11520.17;34758 B11520.79;34842 B11520.34;35233 B11520.102;35421 B11520.35;35233 B11520.\
    104;35421 B11520.36;35970 B11520.60;36112 B11520.37;38637 B11520.71;38698 B11520.38;39651 B115\
    20.61;39756 B11520.39;39651 B11520.72;39756 B11520.40;40231 B11520.62;40307 B11520.41;38637 B1\
    1520.77;38698 B11520.42;39651 B11520.63;39756 B11520.43;39651 B11520.78;39756 B11520.44;40231 \
    B11520.64;40307 B11520.45;40484 B11520.73;40530 B11520.46;40724 B11520.65;40800 B11520.47;4072\
    4 B11520.74;40800 B11520.48;40854 B11520.66;40890 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-283947) 67108864, degreeTerms% "09444 1;09448 -\
    1;17910 -1;19878 -2;21082 -1;23154 -2;27270 -4;31273 -2;30736 -1;36999 -2;38121 -1;34845 -1;35\
    423 -2;36114 -1;38701 -2;39760 -4;40311 -2;40533 -1;40804 -2;40892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09448 B11520.17;17910 B11520.18;19878 B11520.19;19878 B11520.20;21082 B11520.21;23154 B11520.2\
    2;27270 B11520.113;27270 B11520.114;31273 B11520.25;23154 B11520.26;27270 B11520.115;27270 B11\
    520.116;31273 B11520.29;30736 B11520.30;36999 B11520.118;36999 B11520.119;38121 B11520.33;3484\
    5 B11520.34;35423 B11520.35;35423 B11520.36;36114 B11520.37;38701 B11520.38;39760 B11520.39;39\
    760 B11520.40;40311 B11520.41;38701 B11520.42;39760 B11520.43;39760 B11520.44;40311 B11520.45;\
    40533 B11520.46;40804 B11520.47;40804 B11520.48;40892 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-425631) 67108864, degreeTerms% "09444 1;09447 -\
    1;19365 -1;19878 -1;21012 -1;21082 -1;26949 -2;27270 -2;31124 -2;31273 -2;36939 -1;36999 -1;38\
    085 -1;38121 -1;35229 -1;35423 -1;35972 -1;36114 -1;39655 -2;39760 -2;40235 -2;40311 -2;40728 \
    -1;40804 -1;40856 -1;40892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09447 B11520.50;19365 B11520.51;19878 B11520.19;21012 B11520.52;21082 B11520.21;26949 B11520.5\
    3;27270 B11520.113;31124 B11520.54;31273 B11520.25;26949 B11520.55;27270 B11520.115;31124 B115\
    20.56;31273 B11520.29;36939 B11520.57;36999 B11520.118;38085 B11520.58;38121 B11520.33;35229 B\
    11520.59;35423 B11520.35;35972 B11520.60;36114 B11520.37;39655 B11520.61;39760 B11520.39;4023\
    5 B11520.62;40311 B11520.41;39655 B11520.63;39760 B11520.43;40235 B11520.64;40311 B11520.45;40\
    728 B11520.65;40804 B11520.47;40856 B11520.66;40892 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-425631) 67108864, degreeTerms% "09444 1;09447 -\
    1;19365 -1;19878 -1;21012 -1;21082 -1;26949 -2;27270 -2;31124 -2;31273 -2;36939 -1;36999 -1;38\
    085 -1;38121 -1;35229 -1;35423 -1;35972 -1;36114 -1;39655 -2;39760 -2;40235 -2;40311 -2;40728 \
    -1;40804 -1;40856 -1;40892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-178669) 16777216, degreeTerms% "09444 1;09446 -\
    1;22639 -1;23154 -1;26949 -2;27270 -2;31124 -1;31273 -1;30385 -1;30736 -1;36939 -2;36999 -2;38\
    085 -1;38121 -1;38640 -1;38701 -1;39655 -2;39760 -2;40235 -1;40311 -1;40487 -1;40533 -1;40728 \
    -2;40804 -2;40856 -1;40892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09446 B11520.117;22639 B11520.67;23154 B11520.22;26949 B11520.53;27270 B11520.113;26949 B11520\
    .68;27270 B11520.114;31124 B11520.54;31273 B11520.25;30385 B11520.69;30736 B11520.30;36939 B11\
    520.57;36999 B11520.118;36939 B11520.70;36999 B11520.119;38085 B11520.58;38121 B11520.33;3864\
    0 B11520.71;38701 B11520.38;39655 B11520.61;39760 B11520.39;39655 B11520.72;39760 B11520.40;40\
    235 B11520.62;40311 B11520.41;40487 B11520.73;40533 B11520.46;40728 B11520.65;40804 B11520.47;\
    40728 B11520.74;40804 B11520.48;40856 B11520.66;40892 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-178669) 16777216, degreeTerms% "09444 1;09446 -\
    1;22639 -1;23154 -1;26949 -2;27270 -2;31124 -1;31273 -1;30385 -1;30736 -1;36939 -2;36999 -2;38\
    085 -1;38121 -1;38640 -1;38701 -1;39655 -2;39760 -2;40235 -1;40311 -1;40487 -1;40533 -1;40728 \
    -2;40804 -2;40856 -1;40892 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09444 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-605895) 67108864, degreeTerms% "09444 1;09445 -\
    1;34760 -1;34845 -1;35229 -2;35423 -2;35972 -1;36114 -1;38640 -2;38701 -2;39655 -4;39760 -4;40\
    235 -2;40311 -2;40487 -1;40533 -1;40728 -2;40804 -2;40856 -1;40892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09445 B11520.17;34760 B11520.79;34845 B11520.34;35229 B11520.59;35423 B11520.35;35229 B11520.8\
    0;35423 B11520.36;35972 B11520.60;36114 B11520.37;38640 B11520.71;38701 B11520.38;39655 B11520\
    .61;39760 B11520.39;39655 B11520.72;39760 B11520.40;40235 B11520.62;40311 B11520.41;38640 B115\
    20.77;38701 B11520.42;39655 B11520.63;39760 B11520.43;39655 B11520.78;39760 B11520.44;40235 B1\
    1520.64;40311 B11520.45;40487 B11520.73;40533 B11520.46;40728 B11520.65;40804 B11520.47;40728 \
    B11520.74;40804 B11520.48;40856 B11520.66;40892 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-64439) 4194304, degreeTerms% "09449 1;0945\
    5 -1;17911 -1;19879 -1;19881 -1;21083 -1;23152 -1;27270 -1;27272 -1;31274 -1;23155 -1;2727\
    1 -1;27273 -1;31275 -1;30734 -1;36999 -1;37000 -1;38122 -1;34846 -1;35425 -1;35426 -1;3611\
    6 -1;38702 -1;39761 -1;39763 -1;40312 -1;38703 -1;39762 -1;39764 -1;40313 -1;40534 -1;4080\
    5 -1;40806 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09455 B11520.17;17911 B11520.18;19879 B11520.19;19881 B11520.20;21083 B11520.21;23152 B11520.2\
    2;27270 B11520.23;27272 B11520.114;31274 B11520.25;23155 B11520.26;27271 B11520.27;27273 B1152\
    0.116;31275 B11520.29;30734 B11520.30;36999 B11520.31;37000 B11520.32;38122 B11520.33;34846 B1\
    1520.34;35425 B11520.35;35426 B11520.36;36116 B11520.37;38702 B11520.38;39761 B11520.39;39763 \
    B11520.40;40312 B11520.41;38703 B11520.42;39762 B11520.43;39764 B11520.44;40313 B11520.45;4053\
    4 B11520.46;40805 B11520.47;40806 B11520.48;40893 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-660083) 33554432, degreeTerms% "09449 1;09\
    454 -1;19372 -1;19879 -1;21013 -1;21083 -1;26948 -1;27270 -1;31125 -1;31274 -1;26950 -1;27\
    271 -1;31127 -1;31275 -1;36938 -1;36999 -1;38087 -1;38122 -1;35236 -1;35425 -1;35974 -1;36\
    116 -1;39656 -1;39761 -1;40236 -1;40312 -1;39657 -1;39762 -1;40237 -1;40313 -1;40729 -1;40\
    805 -1;40857 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09454 B11520.17;19372 B11520.51;19879 B11520.19;21013 B11520.52;21083 B11520.21;26948 B11520.5\
    3;27270 B11520.23;31125 B11520.54;31274 B11520.25;26950 B11520.55;27271 B11520.27;31127 B11520\
    .56;31275 B11520.29;36938 B11520.57;36999 B11520.31;38087 B11520.58;38122 B11520.33;35236 B115\
    20.102;35425 B11520.35;35974 B11520.60;36116 B11520.37;39656 B11520.61;39761 B11520.39;40236 B\
    11520.62;40312 B11520.41;39657 B11520.63;39762 B11520.43;40237 B11520.64;40313 B11520.45;4072\
    9 B11520.65;40805 B11520.47;40857 B11520.66;40893 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1010771) 33554432, degreeTerms% "09449 1;0\
    9453 -1;19377 -1;19881 -1;21013 -1;21083 -1;26952 -1;27272 -1;31125 -1;31274 -1;26954 -1;2\
    7273 -1;31127 -1;31275 -1;36941 -1;37000 -1;38087 -1;38122 -1;35237 -1;35426 -1;35974 -1;3\
    6116 -1;39658 -1;39763 -1;40236 -1;40312 -1;39659 -1;39764 -1;40237 -1;40313 -1;40730 -1;4\
    0806 -1;40857 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09453 B11520.17;19377 B11520.103;19881 B11520.20;21013 B11520.52;21083 B11520.21;26952 B11520.\
    68;27272 B11520.114;31125 B11520.54;31274 B11520.25;26954 B11520.76;27273 B11520.116;31127 B11\
    520.56;31275 B11520.29;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;35237 B\
    11520.104;35426 B11520.36;35974 B11520.60;36116 B11520.37;39658 B11520.72;39763 B11520.40;4023\
    6 B11520.62;40312 B11520.41;39659 B11520.78;39764 B11520.44;40237 B11520.64;40313 B11520.45;40\
    730 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1774721) 67108864, degreeTerms% "09449 1;0\
    9452 -1;22637 -1;23152 -1;26948 -1;27270 -1;26952 -1;27272 -1;31125 -1;31274 -1;30383 -1;3\
    0734 -1;36938 -1;36999 -1;36941 -1;37000 -1;38087 -1;38122 -1;38641 -1;38702 -1;39656 -1;3\
    9761 -1;39658 -1;39763 -1;40236 -1;40312 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;4\
    0806 -1;40857 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09452 B11520.17;22637 B11520.67;23152 B11520.22;26948 B11520.53;27270 B11520.23;26952 B11520.6\
    8;27272 B11520.114;31125 B11520.54;31274 B11520.25;30383 B11520.69;30734 B11520.30;36938 B1152\
    0.57;36999 B11520.31;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;38641 B11\
    520.71;38702 B11520.38;39656 B11520.61;39761 B11520.39;39658 B11520.72;39763 B11520.40;40236 B\
    11520.62;40312 B11520.41;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;4073\
    0 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1762731) 67108864, degreeTerms% "09449 1;0\
    9451 -1;22640 -1;23155 -1;26950 -1;27271 -1;26954 -1;27273 -1;31127 -1;31275 -1;30383 -1;3\
    0734 -1;36938 -1;36999 -1;36941 -1;37000 -1;38087 -1;38122 -1;38642 -1;38703 -1;39657 -1;3\
    9762 -1;39659 -1;39764 -1;40237 -1;40313 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;4\
    0806 -1;40857 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09451 B11520.17;22640 B11520.75;23155 B11520.26;26950 B11520.55;27271 B11520.27;26954 B11520.7\
    6;27273 B11520.116;31127 B11520.56;31275 B11520.29;30383 B11520.69;30734 B11520.30;36938 B1152\
    0.57;36999 B11520.31;36941 B11520.70;37000 B11520.32;38087 B11520.58;38122 B11520.33;38642 B11\
    520.77;38703 B11520.42;39657 B11520.63;39762 B11520.43;39659 B11520.78;39764 B11520.44;40237 B\
    11520.64;40313 B11520.45;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;4073\
    0 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09449 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1027065) 33554432, degreeTerms% "09449 1;0\
    9450 -1;34761 -1;34846 -1;35236 -1;35425 -1;35237 -1;35426 -1;35974 -1;36116 -1;38641 -1;3\
    8702 -1;39656 -1;39761 -1;39658 -1;39763 -1;40236 -1;40312 -1;38642 -1;38703 -1;39657 -1;3\
    9762 -1;39659 -1;39764 -1;40237 -1;40313 -1;40488 -1;40534 -1;40729 -1;40805 -1;40730 -1;4\
    0806 -1;40857 -1;40893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09450 B11520.17;34761 B11520.79;34846 B11520.34;35236 B11520.102;35425 B11520.35;35237 B11520.\
    104;35426 B11520.36;35974 B11520.60;36116 B11520.37;38641 B11520.71;38702 B11520.38;39656 B115\
    20.61;39761 B11520.39;39658 B11520.72;39763 B11520.40;40236 B11520.62;40312 B11520.41;38642 B1\
    1520.77;38703 B11520.42;39657 B11520.63;39762 B11520.43;39659 B11520.78;39764 B11520.44;40237 \
    B11520.64;40313 B11520.45;40488 B11520.73;40534 B11520.46;40729 B11520.65;40805 B11520.47;4073\
    0 B11520.74;40806 B11520.48;40857 B11520.66;40893 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-280711) 33554432, degreeTerms% "03645 1;03647 \
    -1;09460 -1;11640 -2;11906 -1;14306 -2;15293 -4;15702 -2;15698 -1;15836 -2;15889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03647 B11520.0;09460 B11520.97;11640 B11520.92;11640 B11520.83;11906 B11520.84;14306 B115\
      20.98;15293 B11520.120;15293 B11520.121;15702 B11520.88;14306 B11520.5;15293 B11520.6;15\
      293 B11520.7;15702 B11520.8;15698 B11520.13;15836 B11520.14;15836 B11520.15;15889 B11520\
      .122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-422963) 67108864, degreeTerms% "03645 1;03650 -\
    1;09361 -1;11640 -1;11609 -1;11906 -1;14105 -2;15293 -2;15262 -2;15702 -2;15567 -1;15836 -1;15\
    820 -1;15889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03650 B11520.123;09361 B11520.17;11609 B11520.82;11640 B11520.92;11906 B11520.84;14105 B11520.\
    93;15262 B11520.86;15293 B11520.120;15702 B11520.88;14105 B11520.2;15262 B11520.89;15293 B1152\
    0.6;15702 B11520.8;15567 B11520.10;15820 B11520.124;15836 B11520.14;15889 B11520.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-422963) 67108864, degreeTerms% "03645 1;03650 -\
    1;09361 -1;11640 -1;11609 -1;11906 -1;14105 -2;15293 -2;15262 -2;15702 -2;15567 -1;15836 -1;15\
    820 -1;15889 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03645 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-176185) 16777216, degreeTerms% "03645 1;03646 -\
    1;12201 -1;14306 -1;14105 -2;15293 -2;15262 -1;15702 -1;14391 -1;15698 -1;15567 -2;15836 -2;15\
    820 -1;15889 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03646 B11520.125;12201 B11520.99;14105 B11520.93;14105 B11520.85;15262 B11520.86;14306 B11520.\
    98;15293 B11520.120;15293 B11520.121;15702 B11520.88;14391 B11520.100;15567 B11520.10;15567 B1\
    1520.11;15820 B11520.124;15698 B11520.13;15836 B11520.14;15836 B11520.15;15889 B11520.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-176185) 16777216, degreeTerms% "03645 1;03646 -\
    1;12201 -1;14306 -1;14105 -2;15293 -2;15262 -1;15702 -1;14391 -1;15698 -1;15567 -2;15836 -2;15\
    820 -1;15889 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1157913) 67108864, degreeTerms% "09456 1;09460 \
    -1;17912 -1;19882 -2;21084 -1;23165 -2;27274 -4;31277 -2;30747 -1;37001 -2;38123 -1;34854 -1;3\
    5437 -2;36125 -1;38713 -2;39786 -4;40332 -2;40544 -1;40825 -2;40894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09460 B11520.17;17912 B11520.18;19882 B11520.19;19882 B11520.20;21084 B11520.21;23165 B11520.2\
    2;27274 B11520.113;27274 B11520.114;31277 B11520.25;23165 B11520.26;27274 B11520.115;27274 B11\
    520.116;31277 B11520.29;30747 B11520.30;37001 B11520.118;37001 B11520.119;38123 B11520.33;3485\
    4 B11520.34;35437 B11520.35;35437 B11520.36;36125 B11520.37;38713 B11520.38;39786 B11520.39;39\
    786 B11520.40;40332 B11520.41;38713 B11520.42;39786 B11520.43;39786 B11520.44;40332 B11520.45;\
    40544 B11520.46;40825 B11520.47;40825 B11520.48;40894 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-93089) 8388608, degreeTerms% "09456 1;0945\
    9 -1;19360 -1;19882 -1;21015 -1;21084 -1;26962 -2;27274 -2;31129 -2;31277 -2;36951 -1;3700\
    1 -1;38089 -1;38123 -1;35225 -1;35437 -1;35983 -1;36125 -1;39681 -2;39786 -2;40256 -2;4033\
    2 -2;40749 -1;40825 -1;40858 -1;40894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09459 B11520.50;19360 B11520.51;19882 B11520.19;21015 B11520.52;21084 B11520.21;26962 B11520.5\
    3;27274 B11520.113;31129 B11520.54;31277 B11520.25;26962 B11520.55;27274 B11520.115;31129 B115\
    20.56;31277 B11520.29;36951 B11520.57;37001 B11520.118;38089 B11520.58;38123 B11520.33;35225 B\
    11520.59;35437 B11520.35;35983 B11520.60;36125 B11520.37;39681 B11520.61;39786 B11520.39;4025\
    6 B11520.62;40332 B11520.41;39681 B11520.63;39786 B11520.43;40256 B11520.64;40332 B11520.45;40\
    749 B11520.65;40825 B11520.47;40858 B11520.66;40894 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-93089) 8388608, degreeTerms% "09456 1;0945\
    9 -1;19360 -1;19882 -1;21015 -1;21084 -1;26962 -2;27274 -2;31129 -2;31277 -2;36951 -1;3700\
    1 -1;38089 -1;38123 -1;35225 -1;35437 -1;35983 -1;36125 -1;39681 -2;39786 -2;40256 -2;4033\
    2 -2;40749 -1;40825 -1;40858 -1;40894 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-235155) 33554432, degreeTerms% "09456 1;09458 -\
    1;22650 -1;23165 -1;26962 -2;27274 -2;31129 -1;31277 -1;30396 -1;30747 -1;36951 -2;37001 -2;38\
    089 -1;38123 -1;38652 -1;38713 -1;39681 -2;39786 -2;40256 -1;40332 -1;40498 -1;40544 -1;40749 \
    -2;40825 -2;40858 -1;40894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09458 B11520.117;22650 B11520.67;23165 B11520.22;26962 B11520.53;27274 B11520.113;26962 B11520\
    .68;27274 B11520.114;31129 B11520.54;31277 B11520.25;30396 B11520.69;30747 B11520.30;36951 B11\
    520.57;37001 B11520.118;36951 B11520.70;37001 B11520.119;38089 B11520.58;38123 B11520.33;3865\
    2 B11520.71;38713 B11520.38;39681 B11520.61;39786 B11520.39;39681 B11520.72;39786 B11520.40;40\
    256 B11520.62;40332 B11520.41;40498 B11520.73;40544 B11520.46;40749 B11520.65;40825 B11520.47;\
    40749 B11520.74;40825 B11520.48;40858 B11520.66;40894 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-235155) 33554432, degreeTerms% "09456 1;09458 -\
    1;22650 -1;23165 -1;26962 -2;27274 -2;31129 -1;31277 -1;30396 -1;30747 -1;36951 -2;37001 -2;38\
    089 -1;38123 -1;38652 -1;38713 -1;39681 -2;39786 -2;40256 -1;40332 -1;40498 -1;40544 -1;40749 \
    -2;40825 -2;40858 -1;40894 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09456 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-829777) 67108864, degreeTerms% "09456 1;09457 -\
    1;34769 -1;34854 -1;35225 -2;35437 -2;35983 -1;36125 -1;38652 -2;38713 -2;39681 -4;39786 -4;40\
    256 -2;40332 -2;40498 -1;40544 -1;40749 -2;40825 -2;40858 -1;40894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09457 B11520.17;34769 B11520.79;34854 B11520.34;35225 B11520.59;35437 B11520.35;35225 B11520.8\
    0;35437 B11520.36;35983 B11520.60;36125 B11520.37;38652 B11520.71;38713 B11520.38;39681 B11520\
    .61;39786 B11520.39;39681 B11520.72;39786 B11520.40;40256 B11520.62;40332 B11520.41;38652 B115\
    20.77;38713 B11520.42;39681 B11520.63;39786 B11520.43;39681 B11520.78;39786 B11520.44;40256 B1\
    1520.64;40332 B11520.45;40498 B11520.73;40544 B11520.46;40749 B11520.65;40825 B11520.47;40749 \
    B11520.74;40825 B11520.48;40858 B11520.66;40894 B11520.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1693753) 67108864, degreeTerms% "03671 1;0\
    3674 -1;09467 -1;11647 -1;11678 -1;11915 -1;14267 -1;15298 -1;15343 -1;15713 -1;14313 -1;1\
    5312 -1;15350 -1;15719 -1;15676 -1;15846 -1;15866 -1;15899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03674 B11520.0;09467 B11520.97;11647 B11520.92;11678 B11520.83;11915 B11520.84;14267 B115\
      20.98;15298 B11520.120;15343 B11520.121;15713 B11520.88;14313 B11520.5;15312 B11520.6;15\
      350 B11520.7;15719 B11520.8;15676 B11520.13;15846 B11520.96;15866 B11520.15;15899 B11520\
      .122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-86961) 4194304, degreeTerms% "03671 1;0368\
    3 -1;09373 -1;11647 -1;11621 -1;11915 -1;14060 -1;15298 -1;15267 -1;15713 -1;14118 -1;1531\
    2 -1;15274 -1;15719 -1;15522 -1;15846 -1;15823 -1;15899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03683 B11520.0;09373 B11520.17;11621 B11520.82;11647 B11520.92;11915 B11520.84;14060 B115\
      20.93;15267 B11520.86;15298 B11520.120;15713 B11520.88;14118 B11520.2;15274 B11520.89;15\
      312 B11520.6;15719 B11520.8;15522 B11520.10;15823 B11520.124;15846 B11520.96;15899 B1152\
      0.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-266669) 16777216, degreeTerms% "03671 1;03678 \
    -1;09392 -1;11678 -1;11621 -1;11915 -1;14132 -1;15343 -1;15267 -1;15713 -1;14160 -1;15350 -1;1\
    5274 -1;15719 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03678 B11520.0;09392 B11520.81;11621 B11520.82;11678 B11520.83;11915 B11520.84;14132 B115\
      20.85;15267 B11520.86;15343 B11520.121;15713 B11520.88;14160 B11520.3;15274 B11520.89;15\
      350 B11520.7;15719 B11520.8;15584 B11520.11;15823 B11520.124;15866 B11520.15;15899 B1152\
      0.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-283445) 16777216, degreeTerms% "03671 1;03673 \
    -1;12158 -1;14267 -1;14060 -1;15298 -1;14132 -1;15343 -1;15267 -1;15713 -1;14363 -1;15676 -1;1\
    5522 -1;15846 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03673 B11520.0;12158 B11520.99;14060 B11520.93;14132 B11520.85;15267 B11520.86;14267 B115\
      20.98;15298 B11520.120;15343 B11520.121;15713 B11520.88;14363 B11520.100;15522 B11520.10\
      \x3b15584 B11520.11;15823 B11520.124;15676 B11520.13;15846 B11520.96;15866 B11520.15;158\
      99 B11520.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03671 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1226627) 33554432, degreeTerms% "03671 1;0\
    3672 -1;12213 -1;14313 -1;14118 -1;15312 -1;14160 -1;15350 -1;15274 -1;15719 -1;14363 -1;1\
    5676 -1;15522 -1;15846 -1;15584 -1;15866 -1;15823 -1;15899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03672 B11520.0;12213 B11520.1;14118 B11520.2;14160 B11520.3;15274 B11520.89;14313 B11520.5;153\
    12 B11520.6;15350 B11520.7;15719 B11520.8;14363 B11520.100;15522 B11520.10;15584 B11520.11;158\
    23 B11520.124;15676 B11520.13;15846 B11520.96;15866 B11520.15;15899 B11520.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-310853) 67108864, degreeTerms% "09461 1;09\
    467 -1;17913 -1;19883 -1;19885 -1;21085 -1;23159 -1;27275 -1;27278 -1;31278 -1;23166 -1;27\
    277 -1;27279 -1;31279 -1;30743 -1;37003 -1;37004 -1;38125 -1;34855 -1;35439 -1;35440 -1;36\
    127 -1;38714 -1;39787 -1;39789 -1;40333 -1;38715 -1;39788 -1;39790 -1;40334 -1;40545 -1;40\
    826 -1;40827 -1;40895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09467 B11520.17;17913 B11520.18;19883 B11520.19;19885 B11520.20;21085 B11520.21;23159 B11520.2\
    2;27275 B11520.113;27278 B11520.114;31278 B11520.25;23166 B11520.26;27277 B11520.115;27279 B11\
    520.116;31279 B11520.29;30743 B11520.30;37003 B11520.31;37004 B11520.119;38125 B11520.33;3485\
    5 B11520.34;35439 B11520.35;35440 B11520.36;36127 B11520.37;38714 B11520.38;39787 B11520.39;39\
    789 B11520.40;40333 B11520.41;38715 B11520.42;39788 B11520.43;39790 B11520.44;40334 B11520.45;\
    40545 B11520.46;40826 B11520.47;40827 B11520.48;40895 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11568
end
end

/- ENReplay.Batches.Degree.B0181 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (4281) 33554432, degreeTerms% "09461 1;09466 \
    -1;19361 -1;19883 -1;21016 -1;21085 -1;26956 -1;27275 -1;31130 -1;31278 -1;26963 -1;27277 \
    -1;31132 -1;31279 -1;36945 -1;37003 -1;38091 -1;38125 -1;35227 -1;35439 -1;35985 -1;36127 \
    -1;39682 -1;39787 -1;40257 -1;40333 -1;39683 -1;39788 -1;40258 -1;40334 -1;40750 -1;40826 \
    -1;40859 -1;40895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09466 B11520.17;19361 B11520.51;19883 B11520.19;21016 B11520.52;21085 B11520.21;26956 B11520.5\
    3;27275 B11520.113;31130 B11520.54;31278 B11520.25;26963 B11520.55;27277 B11520.115;31132 B115\
    20.56;31279 B11520.29;36945 B11520.57;37003 B11520.31;38091 B11520.58;38125 B11520.33;35227 B1\
    1520.59;35439 B11520.35;35985 B11520.60;36127 B11520.37;39682 B11520.61;39787 B11520.39;40257 \
    B11520.62;40333 B11520.41;39683 B11520.63;39788 B11520.43;40258 B11520.64;40334 B11520.45;4075\
    0 B11520.65;40826 B11520.47;40859 B11520.66;40895 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-376181) 33554432, degreeTerms% "09461 1;09465 -\
    1;19366 -1;19885 -1;21016 -1;21085 -1;26965 -1;27278 -1;31130 -1;31278 -1;26967 -1;27279 -1;31\
    132 -1;31279 -1;36953 -1;37004 -1;38091 -1;38125 -1;35231 -1;35440 -1;35985 -1;36127 -1;39684 \
    -1;39789 -1;40257 -1;40333 -1;39685 -1;39790 -1;40258 -1;40334 -1;40751 -1;40827 -1;40859 -1;4\
    0895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09465 B11520.17;19366 B11520.126;19885 B11520.20;21016 B11520.52;21085 B11520.21;26965 B11520.\
    68;27278 B11520.114;31130 B11520.54;31278 B11520.25;26967 B11520.76;27279 B11520.116;31132 B11\
    520.56;31279 B11520.29;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;35231 \
    B11520.80;35440 B11520.36;35985 B11520.60;36127 B11520.37;39684 B11520.72;39789 B11520.40;4025\
    7 B11520.62;40333 B11520.41;39685 B11520.78;39790 B11520.44;40258 B11520.64;40334 B11520.45;40\
    751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-71507) 67108864, degreeTerms% "09461 1;0946\
    4 -1;22644 -1;23159 -1;26956 -1;27275 -1;26965 -1;27278 -1;31130 -1;31278 -1;30392 -1;3074\
    3 -1;36945 -1;37003 -1;36953 -1;37004 -1;38091 -1;38125 -1;38653 -1;38714 -1;39682 -1;3978\
    7 -1;39684 -1;39789 -1;40257 -1;40333 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;4082\
    7 -1;40859 -1;40895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09464 B11520.17;22644 B11520.67;23159 B11520.22;26956 B11520.53;27275 B11520.113;26965 B11520.\
    68;27278 B11520.114;31130 B11520.54;31278 B11520.25;30392 B11520.69;30743 B11520.30;36945 B115\
    20.57;37003 B11520.31;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;38653 B\
    11520.71;38714 B11520.38;39682 B11520.61;39787 B11520.39;39684 B11520.72;39789 B11520.40;4025\
    7 B11520.62;40333 B11520.41;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40\
    751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-537181) 67108864, degreeTerms% "09461 1;09463 -\
    1;22651 -1;23166 -1;26963 -1;27277 -1;26967 -1;27279 -1;31132 -1;31279 -1;30392 -1;30743 -1;36\
    945 -1;37003 -1;36953 -1;37004 -1;38091 -1;38125 -1;38654 -1;38715 -1;39683 -1;39788 -1;39685 \
    -1;39790 -1;40258 -1;40334 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;40827 -1;40859 -1;4\
    0895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09463 B11520.17;22651 B11520.75;23166 B11520.26;26963 B11520.55;27277 B11520.115;26967 B11520.\
    76;27279 B11520.116;31132 B11520.56;31279 B11520.29;30392 B11520.69;30743 B11520.30;36945 B115\
    20.57;37003 B11520.31;36953 B11520.70;37004 B11520.119;38091 B11520.58;38125 B11520.33;38654 B\
    11520.77;38715 B11520.42;39683 B11520.63;39788 B11520.43;39685 B11520.78;39790 B11520.44;4025\
    8 B11520.64;40334 B11520.45;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40\
    751 B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09461 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-355961) 67108864, degreeTerms% "09461 1;09462 -\
    1;34770 -1;34855 -1;35227 -1;35439 -1;35231 -1;35440 -1;35985 -1;36127 -1;38653 -1;38714 -1;39\
    682 -1;39787 -1;39684 -1;39789 -1;40257 -1;40333 -1;38654 -1;38715 -1;39683 -1;39788 -1;39685 \
    -1;39790 -1;40258 -1;40334 -1;40499 -1;40545 -1;40750 -1;40826 -1;40751 -1;40827 -1;40859 -1;4\
    0895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09462 B11520.17;34770 B11520.79;34855 B11520.34;35227 B11520.59;35439 B11520.35;35231 B11520.8\
    0;35440 B11520.36;35985 B11520.60;36127 B11520.37;38653 B11520.71;38714 B11520.38;39682 B11520\
    .61;39787 B11520.39;39684 B11520.72;39789 B11520.40;40257 B11520.62;40333 B11520.41;38654 B115\
    20.77;38715 B11520.42;39683 B11520.63;39788 B11520.43;39685 B11520.78;39790 B11520.44;40258 B1\
    1520.64;40334 B11520.45;40499 B11520.73;40545 B11520.46;40750 B11520.65;40826 B11520.47;40751 \
    B11520.74;40827 B11520.48;40859 B11520.66;40895 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-870569) 67108864, degreeTerms% "03708 1;03711 -\
    1;09474 -1;11685 -1;11755 -1;11926 -1;14247 -1;15293 -1;15405 -1;15742 -1;14320 -1;15364 -1;15\
    417 -1;15782 -1;15638 -1;15836 -1;15878 -1;15914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03711 B11520.0;09474 B11520.97;11685 B11520.92;11755 B11520.83;11926 B11520.84;14247 B115\
      20.98;15293 B11520.94;15405 B11520.121;15742 B11520.88;14320 B11520.5;15364 B11520.95;15\
      417 B11520.7;15782 B11520.8;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B11520\
      .122"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-592615) 67108864, degreeTerms% "03708 1;03716 -\
    1;09406 -1;11685 -1;11684 -1;11926 -1;14054 -1;15293 -1;15291 -1;15742 -1;14174 -1;15364 -1;15\
    362 -1;15782 -1;15511 -1;15836 -1;15833 -1;15914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03716 B11520.0;09406 B11520.17;11684 B11520.82;11685 B11520.92;11926 B11520.84;14054 B115\
      20.93;15291 B11520.86;15293 B11520.94;15742 B11520.88;14174 B11520.2;15362 B11520.89;153\
      64 B11520.95;15782 B11520.8;15511 B11520.10;15833 B11520.124;15836 B11520.96;15914 B1152\
      0.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-535071) 67108864, degreeTerms% "03708 1;03712 -\
    1;09472 -1;11755 -1;11684 -1;11926 -1;14244 -1;15405 -1;15291 -1;15742 -1;14317 -1;15417 -1;15\
    362 -1;15782 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03712 B11520.0;09472 B11520.81;11684 B11520.82;11755 B11520.83;11926 B11520.84;14244 B115\
      20.85;15291 B11520.86;15405 B11520.121;15742 B11520.88;14317 B11520.3;15362 B11520.89;15\
      417 B11520.7;15782 B11520.8;15634 B11520.11;15833 B11520.124;15878 B11520.91;15914 B1152\
      0.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-754837) 67108864, degreeTerms% "03708 1;03710 -\
    1;12140 -1;14247 -1;14054 -1;15293 -1;14244 -1;15405 -1;15291 -1;15742 -1;14329 -1;15638 -1;15\
    511 -1;15836 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03710 B11520.0;12140 B11520.99;14054 B11520.93;14244 B11520.85;15291 B11520.86;14247 B115\
      20.98;15293 B11520.94;15405 B11520.121;15742 B11520.88;14329 B11520.100;15511 B11520.10;\
      15634 B11520.11;15833 B11520.124;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B\
      11520.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03708 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-277805) 16777216, degreeTerms% "03708 1;03709 -\
    1;12226 -1;14320 -1;14174 -1;15364 -1;14317 -1;15417 -1;15362 -1;15782 -1;14329 -1;15638 -1;15\
    511 -1;15836 -1;15634 -1;15878 -1;15833 -1;15914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03709 B11520.0;12226 B11520.1;14174 B11520.2;14317 B11520.3;15362 B11520.89;14320 B11520.5;153\
    64 B11520.95;15417 B11520.7;15782 B11520.8;14329 B11520.100;15511 B11520.10;15634 B11520.11;15\
    833 B11520.124;15638 B11520.13;15836 B11520.96;15878 B11520.91;15914 B11520.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1057767) 67108864, degreeTerms% "09468 1;0\
    9474 -1;17914 -1;19886 -1;19893 -1;21086 -1;23156 -1;27274 -1;27286 -1;31281 -1;23167 -1;2\
    7281 -1;27288 -1;31288 -1;30737 -1;37001 -1;37006 -1;38127 -1;34857 -1;35446 -1;35451 -1;3\
    6134 -1;38716 -1;39791 -1;39798 -1;40335 -1;38720 -1;39795 -1;39800 -1;40339 -1;40546 -1;4\
    0828 -1;40832 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09474 B11520.17;17914 B11520.18;19886 B11520.19;19893 B11520.20;21086 B11520.21;23156 B11520.2\
    2;27274 B11520.23;27286 B11520.114;31281 B11520.25;23167 B11520.26;27281 B11520.27;27288 B1152\
    0.116;31288 B11520.29;30737 B11520.30;37001 B11520.31;37006 B11520.32;38127 B11520.33;34857 B1\
    1520.34;35446 B11520.35;35451 B11520.36;36134 B11520.37;38716 B11520.38;39791 B11520.39;39798 \
    B11520.40;40335 B11520.41;38720 B11520.42;39795 B11520.43;39800 B11520.44;40339 B11520.45;4054\
    6 B11520.46;40828 B11520.47;40832 B11520.48;40896 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-380691) 33554432, degreeTerms% "09468 1;09\
    473 -1;19367 -1;19886 -1;21018 -1;21086 -1;26955 -1;27274 -1;31134 -1;31281 -1;26968 -1;27\
    281 -1;31146 -1;31288 -1;36943 -1;37001 -1;38098 -1;38127 -1;35239 -1;35446 -1;35992 -1;36\
    134 -1;39686 -1;39791 -1;40259 -1;40335 -1;39690 -1;39795 -1;40263 -1;40339 -1;40752 -1;40\
    828 -1;40860 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09473 B11520.17;19367 B11520.51;19886 B11520.19;21018 B11520.52;21086 B11520.21;26955 B11520.5\
    3;27274 B11520.23;31134 B11520.54;31281 B11520.25;26968 B11520.55;27281 B11520.27;31146 B11520\
    .56;31288 B11520.29;36943 B11520.57;37001 B11520.31;38098 B11520.58;38127 B11520.33;35239 B115\
    20.59;35446 B11520.35;35992 B11520.60;36134 B11520.37;39686 B11520.61;39791 B11520.39;40259 B1\
    1520.62;40335 B11520.41;39690 B11520.63;39795 B11520.43;40263 B11520.64;40339 B11520.45;40752 \
    B11520.65;40828 B11520.47;40860 B11520.66;40896 B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-816899) 67108864, degreeTerms% "09468 1;09\
    472 -1;19378 -1;19893 -1;21018 -1;21086 -1;26977 -1;27286 -1;31134 -1;31281 -1;26982 -1;27\
    288 -1;31146 -1;31288 -1;36958 -1;37006 -1;38098 -1;38127 -1;35246 -1;35451 -1;35992 -1;36\
    134 -1;39693 -1;39798 -1;40259 -1;40335 -1;39695 -1;39800 -1;40263 -1;40339 -1;40756 -1;40\
    832 -1;40860 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09472 B11520.17;19378 B11520.103;19893 B11520.20;21018 B11520.52;21086 B11520.21;26977 B11520.\
    68;27286 B11520.114;31134 B11520.54;31281 B11520.25;26982 B11520.76;27288 B11520.116;31146 B11\
    520.56;31288 B11520.29;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;35246 B\
    11520.104;35451 B11520.36;35992 B11520.60;36134 B11520.37;39693 B11520.72;39798 B11520.40;4025\
    9 B11520.62;40335 B11520.41;39695 B11520.78;39800 B11520.44;40263 B11520.64;40339 B11520.45;40\
    756 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-990385) 67108864, degreeTerms% "09468 1;09\
    471 -1;22641 -1;23156 -1;26955 -1;27274 -1;26977 -1;27286 -1;31134 -1;31281 -1;30386 -1;30\
    737 -1;36943 -1;37001 -1;36958 -1;37006 -1;38098 -1;38127 -1;38655 -1;38716 -1;39686 -1;39\
    791 -1;39693 -1;39798 -1;40259 -1;40335 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40\
    832 -1;40860 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09471 B11520.17;22641 B11520.67;23156 B11520.22;26955 B11520.53;27274 B11520.23;26977 B11520.6\
    8;27286 B11520.114;31134 B11520.54;31281 B11520.25;30386 B11520.69;30737 B11520.30;36943 B1152\
    0.57;37001 B11520.31;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;38655 B11\
    520.71;38716 B11520.38;39686 B11520.61;39791 B11520.39;39693 B11520.72;39798 B11520.40;40259 B\
    11520.62;40335 B11520.41;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;4075\
    6 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-190357) 16777216, degreeTerms% "09468 1;09\
    470 -1;22652 -1;23167 -1;26968 -1;27281 -1;26982 -1;27288 -1;31146 -1;31288 -1;30386 -1;30\
    737 -1;36943 -1;37001 -1;36958 -1;37006 -1;38098 -1;38127 -1;38659 -1;38720 -1;39690 -1;39\
    795 -1;39695 -1;39800 -1;40263 -1;40339 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40\
    832 -1;40860 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09470 B11520.17;22652 B11520.75;23167 B11520.26;26968 B11520.55;27281 B11520.27;26982 B11520.7\
    6;27288 B11520.116;31146 B11520.56;31288 B11520.29;30386 B11520.69;30737 B11520.30;36943 B1152\
    0.57;37001 B11520.31;36958 B11520.70;37006 B11520.32;38098 B11520.58;38127 B11520.33;38659 B11\
    520.77;38720 B11520.42;39690 B11520.63;39795 B11520.43;39695 B11520.78;39800 B11520.44;40263 B\
    11520.64;40339 B11520.45;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;4075\
    6 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09468 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-923255) 67108864, degreeTerms% "09468 1;09\
    469 -1;34772 -1;34857 -1;35239 -1;35446 -1;35246 -1;35451 -1;35992 -1;36134 -1;38655 -1;38\
    716 -1;39686 -1;39791 -1;39693 -1;39798 -1;40259 -1;40335 -1;38659 -1;38720 -1;39690 -1;39\
    795 -1;39695 -1;39800 -1;40263 -1;40339 -1;40500 -1;40546 -1;40752 -1;40828 -1;40756 -1;40\
    832 -1;40860 -1;40896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09469 B11520.17;34772 B11520.79;34857 B11520.34;35239 B11520.59;35446 B11520.35;35246 B11520.1\
    04;35451 B11520.36;35992 B11520.60;36134 B11520.37;38655 B11520.71;38716 B11520.38;39686 B1152\
    0.61;39791 B11520.39;39693 B11520.72;39798 B11520.40;40259 B11520.62;40335 B11520.41;38659 B11\
    520.77;38720 B11520.42;39690 B11520.63;39795 B11520.43;39695 B11520.78;39800 B11520.44;40263 B\
    11520.64;40339 B11520.45;40500 B11520.73;40546 B11520.46;40752 B11520.65;40828 B11520.47;4075\
    6 B11520.74;40832 B11520.48;40860 B11520.66;40896 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1739779) 67108864, degreeTerms% "03722 1;03724 \
    -1;09480 -1;11691 -1;11760 -1;11931 -1;14274 -2;15305 -2;15411 -2;15753 -2;15657 -1;15841 -1;1\
    5883 -1;15918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03724 B11520.0;09480 B11520.97;11691 B11520.92;11760 B11520.83;11931 B11520.84;14274 B115\
      20.98;15305 B11520.94;15411 B11520.121;15753 B11520.88;14274 B11520.5;15305 B11520.95;15\
      411 B11520.7;15753 B11520.8;15657 B11520.13;15841 B11520.96;15883 B11520.15;15918 B11520\
      .122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-394319) 33554432, degreeTerms% "03722 1;03728 -\
    1;09411 -1;11691 -1;11690 -1;11931 -1;14067 -2;15305 -2;15303 -2;15753 -2;15517 -1;15841 -1;15\
    839 -1;15918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03728 B11520.0;09411 B11520.17;11690 B11520.82;11691 B11520.92;11931 B11520.84;14067 B115\
      20.93;15303 B11520.86;15305 B11520.94;15753 B11520.88;14067 B11520.2;15303 B11520.89;153\
      05 B11520.95;15753 B11520.8;15517 B11520.10;15839 B11520.124;15841 B11520.96;15918 B1152\
      0.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2778541) 67108864, degreeTerms% "03722 1;03725 \
    -1;09478 -1;11760 -1;11690 -1;11931 -1;14271 -2;15411 -2;15303 -2;15753 -2;15654 -1;15883 -1;1\
    5839 -1;15918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03725 B11520.0;09478 B11520.81;11690 B11520.82;11760 B11520.83;11931 B11520.84;14271 B115\
      20.85;15303 B11520.86;15411 B11520.121;15753 B11520.88;14271 B11520.3;15303 B11520.89;15\
      411 B11520.7;15753 B11520.8;15654 B11520.11;15839 B11520.124;15883 B11520.15;15918 B1152\
      0.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03722 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-157755) 16777216, degreeTerms% "03722 1;03723 -\
    1;12165 -1;14274 -1;14067 -1;15305 -1;14271 -1;15411 -1;15303 -1;15753 -1;14347 -1;15657 -1;15\
    517 -1;15841 -1;15654 -1;15883 -1;15839 -1;15918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03723 B11520.125;12165 B11520.99;14067 B11520.93;14271 B11520.85;15303 B11520.86;14274 B11520.\
    98;15305 B11520.94;15411 B11520.121;15753 B11520.88;14347 B11520.100;15517 B11520.10;15654 B11\
    520.11;15839 B11520.124;15657 B11520.13;15841 B11520.96;15883 B11520.15;15918 B11520.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-157755) 16777216, degreeTerms% "03722 1;03723 -\
    1;12165 -1;14274 -1;14067 -1;15305 -1;14271 -1;15411 -1;15303 -1;15753 -1;14347 -1;15657 -1;15\
    517 -1;15841 -1;15654 -1;15883 -1;15839 -1;15918 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-150029) 67108864, degreeTerms% "09475 1;09480 -\
    1;17915 -1;19887 -1;19894 -1;21087 -1;23160 -2;27276 -2;27287 -2;31283 -2;30740 -1;37002 -1;37\
    007 -1;38128 -1;34858 -1;35447 -1;35452 -1;36135 -1;38717 -2;39792 -2;39799 -2;40336 -2;40547 \
    -1;40829 -1;40833 -1;40897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09480 B11520.17;17915 B11520.18;19887 B11520.19;19894 B11520.20;21087 B11520.21;23160 B11520.2\
    2;27276 B11520.23;27287 B11520.114;31283 B11520.25;23160 B11520.26;27276 B11520.27;27287 B1152\
    0.116;31283 B11520.29;30740 B11520.30;37002 B11520.31;37007 B11520.119;38128 B11520.33;34858 B\
    11520.34;35447 B11520.35;35452 B11520.36;36135 B11520.37;38717 B11520.38;39792 B11520.39;3979\
    9 B11520.40;40336 B11520.41;38717 B11520.42;39792 B11520.43;39799 B11520.44;40336 B11520.45;40\
    547 B11520.46;40829 B11520.47;40833 B11520.48;40897 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-80175) 67108864, degreeTerms% "09475 1;0947\
    9 -1;19368 -1;19887 -1;21019 -1;21087 -1;26957 -2;27276 -2;31136 -2;31283 -2;36944 -1;3700\
    2 -1;38099 -1;38128 -1;35240 -1;35447 -1;35993 -1;36135 -1;39687 -2;39792 -2;40260 -2;4033\
    6 -2;40753 -1;40829 -1;40861 -1;40897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09479 B11520.17;19368 B11520.51;19887 B11520.19;21019 B11520.52;21087 B11520.21;26957 B11520.5\
    3;27276 B11520.23;31136 B11520.54;31283 B11520.25;26957 B11520.55;27276 B11520.27;31136 B11520\
    .56;31283 B11520.29;36944 B11520.57;37002 B11520.31;38099 B11520.58;38128 B11520.33;35240 B115\
    20.59;35447 B11520.35;35993 B11520.60;36135 B11520.37;39687 B11520.61;39792 B11520.39;40260 B1\
    1520.62;40336 B11520.41;39687 B11520.63;39792 B11520.43;40260 B11520.64;40336 B11520.45;40753 \
    B11520.65;40829 B11520.47;40861 B11520.66;40897 B11520.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-67789) 16777216, degreeTerms% "09475 1;0947\
    8 -1;19379 -1;19894 -1;21019 -1;21087 -1;26979 -2;27287 -2;31136 -2;31283 -2;36960 -1;3700\
    7 -1;38099 -1;38128 -1;35247 -1;35452 -1;35993 -1;36135 -1;39694 -2;39799 -2;40260 -2;4033\
    6 -2;40757 -1;40833 -1;40861 -1;40897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09478 B11520.17;19379 B11520.103;19894 B11520.20;21019 B11520.52;21087 B11520.21;26979 B11520.\
    68;27287 B11520.114;31136 B11520.54;31283 B11520.25;26979 B11520.76;27287 B11520.116;31136 B11\
    520.56;31283 B11520.29;36960 B11520.70;37007 B11520.119;38099 B11520.58;38128 B11520.33;35247 \
    B11520.104;35452 B11520.36;35993 B11520.60;36135 B11520.37;39694 B11520.72;39799 B11520.40;402\
    60 B11520.62;40336 B11520.41;39694 B11520.78;39799 B11520.44;40260 B11520.64;40336 B11520.45;4\
    0757 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5729) 8388608, degreeTerms% "09475 1;09477 \
    -1;22645 -1;23160 -1;26957 -1;27276 -1;26979 -1;27287 -1;31136 -1;31283 -1;30389 -1;30740 \
    -1;36944 -1;37002 -1;36960 -1;37007 -1;38099 -1;38128 -1;38656 -1;38717 -1;39687 -1;39792 \
    -1;39694 -1;39799 -1;40260 -1;40336 -1;40501 -1;40547 -1;40753 -1;40829 -1;40757 -1;40833 \
    -1;40861 -1;40897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09477 B11520.117;22645 B11520.67;23160 B11520.22;26957 B11520.53;27276 B11520.23;26979 B11520.\
    68;27287 B11520.114;31136 B11520.54;31283 B11520.25;30389 B11520.69;30740 B11520.30;36944 B115\
    20.57;37002 B11520.31;36960 B11520.70;37007 B11520.119;38099 B11520.58;38128 B11520.33;38656 B\
    11520.71;38717 B11520.38;39687 B11520.61;39792 B11520.39;39694 B11520.72;39799 B11520.40;4026\
    0 B11520.62;40336 B11520.41;40501 B11520.73;40547 B11520.46;40753 B11520.65;40829 B11520.47;40\
    757 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-5729) 8388608, degreeTerms% "09475 1;09477 \
    -1;22645 -1;23160 -1;26957 -1;27276 -1;26979 -1;27287 -1;31136 -1;31283 -1;30389 -1;30740 \
    -1;36944 -1;37002 -1;36960 -1;37007 -1;38099 -1;38128 -1;38656 -1;38717 -1;39687 -1;39792 \
    -1;39694 -1;39799 -1;40260 -1;40336 -1;40501 -1;40547 -1;40753 -1;40829 -1;40757 -1;40833 \
    -1;40861 -1;40897 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09475 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-33437) 2097152, degreeTerms% "09475 1;0947\
    6 -1;34773 -1;34858 -1;35240 -1;35447 -1;35247 -1;35452 -1;35993 -1;36135 -1;38656 -2;3871\
    7 -2;39687 -2;39792 -2;39694 -2;39799 -2;40260 -2;40336 -2;40501 -1;40547 -1;40753 -1;4082\
    9 -1;40757 -1;40833 -1;40861 -1;40897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09476 B11520.17;34773 B11520.79;34858 B11520.34;35240 B11520.59;35447 B11520.35;35247 B11520.1\
    04;35452 B11520.36;35993 B11520.60;36135 B11520.37;38656 B11520.71;38717 B11520.38;39687 B1152\
    0.61;39792 B11520.39;39694 B11520.72;39799 B11520.40;40260 B11520.62;40336 B11520.41;38656 B11\
    520.77;38717 B11520.42;39687 B11520.63;39792 B11520.43;39694 B11520.78;39799 B11520.44;40260 B\
    11520.64;40336 B11520.45;40501 B11520.73;40547 B11520.46;40753 B11520.65;40829 B11520.47;4075\
    7 B11520.74;40833 B11520.48;40861 B11520.66;40897 B11520.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-680585) 33554432, degreeTerms% "03736 1;03739 \
    -1;09486 -1;11723 -2;11936 -1;14253 -1;15343 -2;15759 -1;14326 -1;15400 -2;15787 -1;15644 -1;1\
    5866 -2;15923 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03739 B11520.0;09486 B11520.97;11723 B11520.92;11723 B11520.83;11936 B11520.84;14253 B115\
      20.98;15343 B11520.94;15343 B11520.87;15759 B11520.88;14326 B11520.5;15400 B11520.95;154\
      00 B11520.90;15787 B11520.8;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B11520\
      .122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-165017) 33554432, degreeTerms% "03736 1;03743 \
    -1;09429 -1;11723 -1;11704 -1;11936 -1;14079 -1;15343 -1;15317 -1;15759 -1;14205 -1;15400 -1;1\
    5374 -1;15787 -1;15535 -1;15866 -1;15849 -1;15923 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03743 B11520.123;09429 B11520.17;11704 B11520.82;11723 B11520.92;11936 B11520.84;14079 B11520.\
    93;15317 B11520.86;15343 B11520.94;15759 B11520.88;14205 B11520.2;15374 B11520.89;15400 B11520\
    .95;15787 B11520.8;15535 B11520.10;15849 B11520.124;15866 B11520.96;15923 B11520.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-165017) 33554432, degreeTerms% "03736 1;03743 \
    -1;09429 -1;11723 -1;11704 -1;11936 -1;14079 -1;15343 -1;15317 -1;15759 -1;14205 -1;15400 -1;1\
    5374 -1;15787 -1;15535 -1;15866 -1;15849 -1;15923 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-318537) 67108864, degreeTerms% "03736 1;03738 \
    -1;12146 -1;14253 -1;14079 -2;15343 -2;15317 -1;15759 -1;14335 -1;15644 -1;15535 -2;15866 -2;1\
    5849 -1;15923 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03738 B11520.0;12146 B11520.99;14079 B11520.93;14079 B11520.85;15317 B11520.86;14253 B115\
      20.98;15343 B11520.94;15343 B11520.87;15759 B11520.88;14335 B11520.100;15535 B11520.10;1\
      5535 B11520.11;15849 B11520.124;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B1\
      1520.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03736 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-738913) 33554432, degreeTerms% "03736 1;03737 \
    -1;12232 -1;14326 -1;14205 -2;15400 -2;15374 -1;15787 -1;14335 -1;15644 -1;15535 -2;15866 -2;1\
    5849 -1;15923 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03737 B11520.0;12232 B11520.1;14205 B11520.2;14205 B11520.3;15374 B11520.89;14326 B11520.5;154\
    00 B11520.95;15400 B11520.90;15787 B11520.8;14335 B11520.100;15535 B11520.10;15535 B11520.11;1\
    5849 B11520.124;15644 B11520.13;15866 B11520.96;15866 B11520.91;15923 B11520.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1894241) 67108864, degreeTerms% "09481 1;09486 \
    -1;17916 -1;19889 -2;21088 -1;23157 -1;27278 -2;31284 -1;23168 -1;27285 -2;31289 -1;30738 -1;3\
    7004 -2;38129 -1;34859 -1;35448 -2;36136 -1;38718 -1;39793 -2;40337 -1;38721 -1;39797 -2;4034\
    0 -1;40548 -1;40830 -2;40898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09486 B11520.17;17916 B11520.18;19889 B11520.19;19889 B11520.20;21088 B11520.21;23157 B11520.2\
    2;27278 B11520.23;27278 B11520.24;31284 B11520.25;23168 B11520.26;27285 B11520.27;27285 B11520\
    .28;31289 B11520.29;30738 B11520.30;37004 B11520.31;37004 B11520.32;38129 B11520.33;34859 B115\
    20.34;35448 B11520.35;35448 B11520.36;36136 B11520.37;38718 B11520.38;39793 B11520.39;39793 B1\
    1520.40;40337 B11520.41;38721 B11520.42;39797 B11520.43;39797 B11520.44;40340 B11520.45;40548 \
    B11520.46;40830 B11520.47;40830 B11520.48;40898 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-177693) 67108864, degreeTerms% "09481 1;09485 -\
    1;19373 -1;19889 -1;21021 -1;21088 -1;26959 -1;27278 -1;31137 -1;31284 -1;26972 -1;27285 -1;31\
    147 -1;31289 -1;36947 -1;37004 -1;38100 -1;38129 -1;35243 -1;35448 -1;35994 -1;36136 -1;39688 \
    -1;39793 -1;40261 -1;40337 -1;39692 -1;39797 -1;40264 -1;40340 -1;40754 -1;40830 -1;40862 -1;4\
    0898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09485 B11520.50;19373 B11520.51;19889 B11520.19;21021 B11520.52;21088 B11520.21;26959 B11520.5\
    3;27278 B11520.23;31137 B11520.54;31284 B11520.25;26972 B11520.55;27285 B11520.27;31147 B11520\
    .56;31289 B11520.29;36947 B11520.57;37004 B11520.31;38100 B11520.58;38129 B11520.33;35243 B115\
    20.59;35448 B11520.35;35994 B11520.60;36136 B11520.37;39688 B11520.61;39793 B11520.39;40261 B1\
    1520.62;40337 B11520.41;39692 B11520.63;39797 B11520.43;40264 B11520.64;40340 B11520.45;40754 \
    B11520.65;40830 B11520.47;40862 B11520.66;40898 B11520.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-177693) 67108864, degreeTerms% "09481 1;09485 -\
    1;19373 -1;19889 -1;21021 -1;21088 -1;26959 -1;27278 -1;31137 -1;31284 -1;26972 -1;27285 -1;31\
    147 -1;31289 -1;36947 -1;37004 -1;38100 -1;38129 -1;35243 -1;35448 -1;35994 -1;36136 -1;39688 \
    -1;39793 -1;40261 -1;40337 -1;39692 -1;39797 -1;40264 -1;40340 -1;40754 -1;40830 -1;40862 -1;4\
    0898 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-19731) 33554432, degreeTerms% "09481 1;0948\
    4 -1;22642 -1;23157 -1;26959 -2;27278 -2;31137 -1;31284 -1;30387 -1;30738 -1;36947 -2;3700\
    4 -2;38100 -1;38129 -1;38657 -1;38718 -1;39688 -2;39793 -2;40261 -1;40337 -1;40502 -1;4054\
    8 -1;40754 -2;40830 -2;40862 -1;40898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09484 B11520.17;22642 B11520.67;23157 B11520.22;26959 B11520.53;27278 B11520.23;26959 B11520.6\
    8;27278 B11520.24;31137 B11520.54;31284 B11520.25;30387 B11520.69;30738 B11520.30;36947 B11520\
    .57;37004 B11520.31;36947 B11520.70;37004 B11520.32;38100 B11520.58;38129 B11520.33;38657 B115\
    20.71;38718 B11520.38;39688 B11520.61;39793 B11520.39;39688 B11520.72;39793 B11520.40;40261 B1\
    1520.62;40337 B11520.41;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 \
    B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4273) 33554432, degreeTerms% "09481 1;0948\
    3 -1;22653 -1;23168 -1;26972 -2;27285 -2;31147 -1;31289 -1;30387 -1;30738 -1;36947 -2;3700\
    4 -2;38100 -1;38129 -1;38660 -1;38721 -1;39692 -2;39797 -2;40264 -1;40340 -1;40502 -1;4054\
    8 -1;40754 -2;40830 -2;40862 -1;40898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09483 B11520.17;22653 B11520.75;23168 B11520.26;26972 B11520.55;27285 B11520.27;26972 B11520.7\
    6;27285 B11520.28;31147 B11520.56;31289 B11520.29;30387 B11520.69;30738 B11520.30;36947 B11520\
    .57;37004 B11520.31;36947 B11520.70;37004 B11520.32;38100 B11520.58;38129 B11520.33;38660 B115\
    20.77;38721 B11520.42;39692 B11520.63;39797 B11520.43;39692 B11520.78;39797 B11520.44;40264 B1\
    1520.64;40340 B11520.45;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 \
    B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09481 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4229) 262144, degreeTerms% "09481 1;09482 -1;34\
    774 -1;34859 -1;35243 -2;35448 -2;35994 -1;36136 -1;38657 -1;38718 -1;39688 -2;39793 -2;40261 \
    -1;40337 -1;38660 -1;38721 -1;39692 -2;39797 -2;40264 -1;40340 -1;40502 -1;40548 -1;40754 -2;4\
    0830 -2;40862 -1;40898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09482 B11520.17;34774 B11520.79;34859 B11520.34;35243 B11520.59;35448 B11520.35;35243 B11520.8\
    0;35448 B11520.36;35994 B11520.60;36136 B11520.37;38657 B11520.71;38718 B11520.38;39688 B11520\
    .61;39793 B11520.39;39688 B11520.72;39793 B11520.40;40261 B11520.62;40337 B11520.41;38660 B115\
    20.77;38721 B11520.42;39692 B11520.63;39797 B11520.43;39692 B11520.78;39797 B11520.44;40264 B1\
    1520.64;40340 B11520.45;40502 B11520.73;40548 B11520.46;40754 B11520.65;40830 B11520.47;40754 \
    B11520.74;40830 B11520.48;40862 B11520.66;40898 B11520.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-917263) 33554432, degreeTerms% "03750 1;03752 -\
    1;09491 -1;11730 -2;11941 -1;14281 -2;15357 -2;15386 -2;15770 -2;15662 -1;15873 -2;15927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03752 B11520.0;09491 B11520.97;11730 B11520.92;11730 B11520.106;11941 B11520.84;14281 B11520.9\
    8;15357 B11520.94;15386 B11520.87;15770 B11520.88;14281 B11520.111;15386 B11520.95;15357 B1152\
    0.90;15770 B11520.108;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-174447) 16777216, degreeTerms% "03750 1;03756 -\
    1;09436 -1;11730 -1;11709 -1;11941 -1;14098 -1;15357 -1;15327 -2;15770 -2;14186 -1;15386 -1;15\
    548 -1;15873 -1;15854 -1;15927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03756 B11520.127;09436 B11520.17;11709 B11520.82;11730 B11520.92;11941 B11520.84;14098 B11520.\
    93;15327 B11520.86;15357 B11520.94;15770 B11520.88;14186 B11520.2;15327 B11520.107;15386 B1152\
    0.95;15770 B11520.108;15548 B11520.10;15854 B11520.124;15873 B11520.96;15927 B11520.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-174447) 16777216, degreeTerms% "03750 1;03756 -\
    1;09436 -1;11730 -1;11709 -1;11941 -1;14186 -1;15386 -1;15327 -2;15770 -2;14098 -1;15357 -1;15\
    548 -1;15873 -1;15854 -1;15927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03756 B11520.127;09436 B11520.17;11709 B11520.82;11730 B11520.92;11941 B11520.84;14098 B11520.\
    93;15327 B11520.86;15357 B11520.94;15770 B11520.88;14186 B11520.2;15327 B11520.107;15386 B1152\
    0.95;15770 B11520.108;15548 B11520.10;15854 B11520.124;15873 B11520.96;15927 B11520.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-370651) 33554432, degreeTerms% "03750 1;03751 -\
    1;12177 -1;14281 -1;14098 -1;15357 -1;14186 -1;15386 -1;15327 -1;15770 -1;14352 -1;15662 -1;15\
    548 -2;15873 -2;15854 -1;15927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03751 B11520.127;12177 B11520.99;14098 B11520.93;14186 B11520.85;15327 B11520.86;14281 B11520.\
    98;15357 B11520.94;15386 B11520.87;15770 B11520.88;14352 B11520.100;15548 B11520.10;15548 B115\
    20.109;15854 B11520.124;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03750 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-370651) 33554432, degreeTerms% "03750 1;03751 \
    -1;12177 -1;14281 -1;14186 -1;15386 -1;14098 -1;15357 -1;15327 -1;15770 -1;14352 -1;15662 -1;1\
    5548 -2;15873 -2;15854 -1;15927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "03751 B11520.127;12177 B11520.99;14098 B11520.93;14186 B11520.85;15327 B11520.86;14281 B11520.\
    98;15357 B11520.94;15386 B11520.87;15770 B11520.88;14352 B11520.100;15548 B11520.10;15548 B115\
    20.109;15854 B11520.124;15662 B11520.13;15873 B11520.96;15873 B11520.110;15927 B11520.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (130827) 33554432, degreeTerms% "09487 1;09491 -\
    1;17917 -1;19890 -2;21089 -1;23161 -2;27280 -2;27283 -2;31286 -2;30741 -1;37005 -2;38130 -1;34\
    860 -1;35449 -2;36137 -1;38719 -2;39794 -2;39796 -2;40338 -2;40549 -1;40831 -2;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09491 B11520.17;17917 B11520.18;19890 B11520.19;19890 B11520.128;21089 B11520.21;23161 B1\
      1520.22;27280 B11520.23;27283 B11520.24;31286 B11520.25;23161 B11520.129;27283 B11520.27\
      \x3b27280 B11520.28;31286 B11520.130;30741 B11520.30;37005 B11520.31;37005 B11520.131;38\
      130 B11520.33;34860 B11520.34;35449 B11520.35;35449 B11520.132;36137 B11520.37;38719 B11\
      520.38;39794 B11520.39;39796 B11520.40;40338 B11520.41;38719 B11520.133;39796 B11520.43;\
      39794 B11520.44;40338 B11520.134;40549 B11520.46;40831 B11520.47;40831 B11520.135;40899 \
      B11520.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-55565) 67108864, degreeTerms% "09487 1;09490 -\
    1;19374 -1;19890 -1;21022 -1;21089 -1;26961 -1;27280 -1;31139 -2;31286 -2;26970 -1;27283 -1;36\
    949 -1;37005 -1;38101 -1;38130 -1;35244 -1;35449 -1;35995 -1;36137 -1;39689 -1;39794 -1;40262 \
    -2;40338 -2;39691 -1;39796 -1;40755 -1;40831 -1;40863 -1;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09490 B11520.136;19374 B11520.51;19890 B11520.19;21022 B11520.52;21089 B11520.21;26961 B11520.\
    53;27280 B11520.23;31139 B11520.54;31286 B11520.25;26970 B11520.55;27283 B11520.27;31139 B1152\
    0.137;31286 B11520.130;36949 B11520.57;37005 B11520.31;38101 B11520.58;38130 B11520.33;35244 B\
    11520.59;35449 B11520.35;35995 B11520.60;36137 B11520.37;39689 B11520.61;39794 B11520.39;4026\
    2 B11520.62;40338 B11520.41;39691 B11520.63;39796 B11520.43;40262 B11520.138;40338 B11520.134;\
    40755 B11520.65;40831 B11520.47;40863 B11520.66;40899 B11520.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-55565) 67108864, degreeTerms% "09487 1;09490 -\
    1;19374 -1;19890 -1;21022 -1;21089 -1;26970 -1;27283 -1;31139 -2;31286 -2;26961 -1;27280 -1;36\
    949 -1;37005 -1;38101 -1;38130 -1;35244 -1;35449 -1;35995 -1;36137 -1;39691 -1;39796 -1;40262 \
    -2;40338 -2;39689 -1;39794 -1;40755 -1;40831 -1;40863 -1;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09490 B11520.136;19374 B11520.51;19890 B11520.19;21022 B11520.52;21089 B11520.21;26961 B11520.\
    53;27280 B11520.23;31139 B11520.54;31286 B11520.25;26970 B11520.55;27283 B11520.27;31139 B1152\
    0.137;31286 B11520.130;36949 B11520.57;37005 B11520.31;38101 B11520.58;38130 B11520.33;35244 B\
    11520.59;35449 B11520.35;35995 B11520.60;36137 B11520.37;39689 B11520.61;39794 B11520.39;4026\
    2 B11520.62;40338 B11520.41;39691 B11520.63;39796 B11520.43;40262 B11520.138;40338 B11520.134;\
    40755 B11520.65;40831 B11520.47;40863 B11520.66;40899 B11520.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (183029) 33554432, degreeTerms% "09487 1;09489 -\
    1;22646 -1;23161 -1;26961 -1;27280 -1;26970 -1;27283 -1;31139 -1;31286 -1;30390 -1;30741 -1;36\
    949 -2;37005 -2;38101 -1;38130 -1;38658 -1;38719 -1;39689 -1;39794 -1;39691 -1;39796 -1;40262 \
    -1;40338 -1;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09489 B11520.136;22646 B11520.67;23161 B11520.22;26961 B11520.53;27280 B11520.23;26970 B11520.\
    68;27283 B11520.24;31139 B11520.54;31286 B11520.25;30390 B11520.69;30741 B11520.30;36949 B1152\
    0.57;37005 B11520.31;36949 B11520.139;37005 B11520.131;38101 B11520.58;38130 B11520.33;38658 B\
    11520.71;38719 B11520.38;39689 B11520.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;4026\
    2 B11520.62;40338 B11520.41;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;40\
    755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (183029) 33554432, degreeTerms% "09487 1;09489 -\
    1;22646 -1;23161 -1;26970 -1;27283 -1;26961 -1;27280 -1;31139 -1;31286 -1;30390 -1;30741 -1;36\
    949 -2;37005 -2;38101 -1;38130 -1;38658 -1;38719 -1;39691 -1;39796 -1;39689 -1;39794 -1;40262 \
    -1;40338 -1;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09489 B11520.136;22646 B11520.67;23161 B11520.22;26961 B11520.53;27280 B11520.23;26970 B11520.\
    68;27283 B11520.24;31139 B11520.54;31286 B11520.25;30390 B11520.69;30741 B11520.30;36949 B1152\
    0.57;37005 B11520.31;36949 B11520.139;37005 B11520.131;38101 B11520.58;38130 B11520.33;38658 B\
    11520.71;38719 B11520.38;39689 B11520.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;4026\
    2 B11520.62;40338 B11520.41;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;40\
    755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1791, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09487 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1253525) 67108864, degreeTerms% "09487 1;09488 \
    -1;34775 -1;34860 -1;35244 -2;35449 -2;35995 -1;36137 -1;38658 -2;38719 -2;39689 -2;39794 -2;3\
    9691 -2;39796 -2;40262 -2;40338 -2;40503 -1;40549 -1;40755 -2;40831 -2;40863 -1;40899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09488 B11520.17;34775 B11520.79;34860 B11520.34;35244 B11520.59;35449 B11520.35;35244 B11520.1\
    41;35449 B11520.132;35995 B11520.60;36137 B11520.37;38658 B11520.71;38719 B11520.38;39689 B115\
    20.61;39794 B11520.39;39691 B11520.72;39796 B11520.40;40262 B11520.62;40338 B11520.41;38658 B1\
    1520.142;38719 B11520.133;39691 B11520.63;39796 B11520.43;39689 B11520.78;39794 B11520.44;4026\
    2 B11520.138;40338 B11520.134;40503 B11520.73;40549 B11520.46;40755 B11520.65;40831 B11520.47;\
    40755 B11520.140;40831 B11520.135;40863 B11520.66;40899 B11520.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-6167373) 67108864, degreeTerms% "09492 1;09494 \
    -1;18200 -1;20103 -1;20109 -1;21095 -1;24856 -1;28442 -1;28450 -1;31382 -1;27398 -1;28457 -2;3\
    1299 -2;31398 -2;37037 -1;38266 -2;38807 -2;27403 -1;31306 -1;28468 -1;31403 -1;28472 -1;3827\
    4 -1;37051 -1;38816 -1;38286 -1;38830 -2;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09494 B11520.143;18200 B11520.144;20103 B11520.145;20109 B11520.146;21095 B11520.147;24856 B11\
    520.148;28442 B11520.149;28450 B11520.150;31382 B11520.151;27398 B11520.152;28457 B11520.153;3\
    1299 B11520.154;31398 B11520.155;28457 B11520.156;37037 B11520.157;38266 B11520.158;38807 B115\
    20.159;27403 B11520.160;31306 B11520.161;28468 B11520.162;31403 B11520.163;28472 B11520.164;38\
    274 B11520.165;37051 B11520.166;38816 B11520.167;31299 B11520.168;38266 B11520.169;38286 B1152\
    0.170;38830 B11520.171;31398 B11520.172;38807 B11520.173;38830 B11520.174;40907 B11520.175"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (58619) 33554432, degreeTerms% "09492 1;0949\
    5 -1;18210 -1;20103 -1;20115 -1;21095 -1;27415 -1;28442 -2;31292 -2;31382 -2;24856 -1;2845\
    7 -1;28472 -1;31398 -1;37037 -1;38274 -2;38807 -2;27417 -1;31306 -1;28475 -1;31403 -1;3828\
    0 -1;38816 -2;28450 -1;38266 -1;37051 -1;38830 -1;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09495 B11520.143;18210 B11520.176;20103 B11520.145;20115 B11520.177;21095 B11520.147;27415 B11\
    520.178;28442 B11520.149;31292 B11520.179;31382 B11520.151;24856 B11520.180;28457 B11520.153;2\
    8472 B11520.181;31398 B11520.155;28442 B11520.182;37037 B11520.157;38274 B11520.183;38807 B115\
    20.159;27417 B11520.184;31306 B11520.161;28475 B11520.185;31403 B11520.163;31292 B11520.186;38\
    274 B11520.165;38280 B11520.187;38816 B11520.167;28450 B11520.188;38266 B11520.169;37051 B1152\
    0.189;38830 B11520.171;31382 B11520.190;38807 B11520.173;38816 B11520.191;40907 B11520.175"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3069867) 67108864, degreeTerms% "09492 1;09493 -\
    1;18214 -1;20109 -1;20115 -1;21095 -1;27417 -1;28450 -1;31292 -1;31382 -1;27403 -1;31299 -1;28\
    472 -1;31398 -1;31306 -1;38266 -1;38274 -1;38807 -1;24867 -1;28468 -2;28475 -2;31403 -2;37051 \
    -2;38280 -1;38816 -2;38286 -1;38830 -2;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09493 B11520.143;18214 B11520.192;20109 B11520.146;20115 B11520.177;21095 B11520.147;27417 B11\
    520.193;28450 B11520.150;31292 B11520.179;31382 B11520.151;27403 B11520.194;31299 B11520.154;2\
    8472 B11520.181;31398 B11520.155;31306 B11520.195;38266 B11520.158;38274 B11520.183;38807 B115\
    20.159;24867 B11520.196;28468 B11520.162;28475 B11520.185;31403 B11520.163;28475 B11520.197;37\
    051 B11520.166;38280 B11520.187;38816 B11520.167;28468 B11520.198;38286 B11520.170;37051 B1152\
    0.189;38830 B11520.171;31403 B11520.199;38830 B11520.174;38816 B11520.191;40907 B11520.175"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (58619) 33554432, degreeTerms% "09492 1;0949\
    5 -1;18210 -1;24856 -1;27415 -1;28442 -2;27417 -1;28450 -1;31292 -2;31382 -2;20103 -1;2845\
    7 -1;37037 -1;31306 -1;38266 -1;38274 -2;38807 -2;20115 -1;28472 -1;28475 -1;37051 -1;3828\
    0 -1;38816 -2;21095 -1;31398 -1;31403 -1;38830 -1;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09495 B11520.143;18210 B11520.176;20103 B11520.145;20115 B11520.177;21095 B11520.147;27415 B11\
    520.178;28442 B11520.149;31292 B11520.179;31382 B11520.151;24856 B11520.180;28457 B11520.153;2\
    8472 B11520.181;31398 B11520.155;28442 B11520.182;37037 B11520.157;38274 B11520.183;38807 B115\
    20.159;27417 B11520.184;31306 B11520.161;28475 B11520.185;31403 B11520.163;31292 B11520.186;38\
    274 B11520.165;38280 B11520.187;38816 B11520.167;28450 B11520.188;38266 B11520.169;37051 B1152\
    0.189;38830 B11520.171;31382 B11520.190;38807 B11520.173;38816 B11520.191;40907 B11520.175"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6167373) 67108864, degreeTerms% "09492 1;09494 \
    -1;18200 -1;27398 -1;24856 -1;28457 -2;27403 -1;31299 -2;28472 -1;31398 -2;20103 -1;28442 -1;3\
    7037 -1;31306 -1;38266 -2;38274 -1;38807 -2;20109 -1;28450 -1;28468 -1;38286 -1;37051 -1;3883\
    0 -2;21095 -1;31382 -1;31403 -1;38816 -1;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09494 B11520.143;18200 B11520.144;20103 B11520.145;20109 B11520.146;21095 B11520.147;24856 B11\
    520.148;28442 B11520.149;28450 B11520.150;31382 B11520.151;27398 B11520.152;28457 B11520.153;3\
    1299 B11520.154;31398 B11520.155;28457 B11520.156;37037 B11520.157;38266 B11520.158;38807 B115\
    20.159;27403 B11520.160;31306 B11520.161;28468 B11520.162;31403 B11520.163;28472 B11520.164;38\
    274 B11520.165;37051 B11520.166;38816 B11520.167;31299 B11520.168;38266 B11520.169;38286 B1152\
    0.170;38830 B11520.171;31398 B11520.172;38807 B11520.173;38830 B11520.174;40907 B11520.175"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09492 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3069867) 67108864, degreeTerms% "09492 1;09493 -\
    1;18214 -1;27403 -1;27417 -1;31306 -1;24867 -1;28468 -2;28475 -2;31403 -2;20115 -1;28472 -1;31\
    292 -1;38274 -1;37051 -2;38280 -1;38816 -2;20109 -1;31299 -1;28450 -1;38266 -1;38286 -1;38830 \
    -2;21095 -1;31398 -1;31382 -1;38807 -1;40907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09493 B11520.143;18214 B11520.192;20109 B11520.146;20115 B11520.177;21095 B11520.147;27417 B11\
    520.193;28450 B11520.150;31292 B11520.179;31382 B11520.151;27403 B11520.194;31299 B11520.154;2\
    8472 B11520.181;31398 B11520.155;31306 B11520.195;38266 B11520.158;38274 B11520.183;38807 B115\
    20.159;24867 B11520.196;28468 B11520.162;28475 B11520.185;31403 B11520.163;28475 B11520.197;37\
    051 B11520.166;38280 B11520.187;38816 B11520.167;28468 B11520.198;38286 B11520.170;37051 B1152\
    0.189;38830 B11520.171;31403 B11520.199;38830 B11520.174;38816 B11520.191;40907 B11520.175"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2767939) 33554432, degreeTerms% "09496 1;09500 \
    -1;18201 -1;20104 -2;21096 -1;24857 -1;28443 -2;31383 -1;27399 -2;28459 -2;31301 -2;31399 -2;2\
    8460 -2;37039 -2;38267 -2;38808 -2;31302 -1;38273 -2;38831 -1;31400 -1;38815 -2;40908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09500 B11520.200;18201 B11520.144;20104 B11520.145;20104 B11520.146;21096 B11520.147;24857 B11\
    520.148;28443 B11520.149;28443 B11520.150;31383 B11520.151;27399 B11520.152;28459 B11520.153;3\
    1301 B11520.154;31399 B11520.155;28460 B11520.156;37039 B11520.157;38267 B11520.158;38808 B115\
    20.159;27399 B11520.160;31301 B11520.161;28459 B11520.162;31399 B11520.163;28460 B11520.164;38\
    267 B11520.165;37039 B11520.166;38808 B11520.167;31302 B11520.168;38273 B11520.169;38273 B1152\
    0.201;38831 B11520.171;31400 B11520.172;38815 B11520.173;38815 B11520.202;40908 B11520.175"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4811815) 33554432, degreeTerms% "09496 1;09499 \
    -1;18211 -1;20104 -1;20116 -1;21096 -1;27416 -1;28443 -1;31293 -1;31383 -1;24863 -1;28459 -1;2\
    8473 -2;31399 -2;28448 -1;37039 -1;38276 -2;38808 -2;27408 -1;31301 -1;31297 -1;38267 -1;2845\
    3 -1;38273 -1;37052 -1;38831 -1;31389 -1;38815 -1;38817 -1;40908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09499 B11520.203;18211 B11520.176;20104 B11520.145;20116 B11520.177;21096 B11520.147;27416 B11\
    520.178;28443 B11520.149;31293 B11520.179;31383 B11520.151;24863 B11520.180;28459 B11520.153;2\
    8473 B11520.181;31399 B11520.155;28448 B11520.182;37039 B11520.157;38276 B11520.183;38808 B115\
    20.159;27408 B11520.184;31301 B11520.161;28473 B11520.185;31399 B11520.163;31297 B11520.186;38\
    267 B11520.165;38276 B11520.204;38808 B11520.167;28453 B11520.188;38273 B11520.169;37052 B1152\
    0.189;38831 B11520.171;31389 B11520.190;38815 B11520.173;38817 B11520.191;40908 B11520.175"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4811815) 33554432, degreeTerms% "09496 1;09499 \
    -1;18211 -1;20104 -1;20116 -1;21096 -1;27416 -1;28443 -1;31293 -1;31383 -1;27408 -1;31301 -1;2\
    8473 -2;31399 -2;31297 -1;38267 -1;38276 -2;38808 -2;24863 -1;28459 -1;28448 -1;37039 -1;2845\
    3 -1;38273 -1;37052 -1;38831 -1;31389 -1;38815 -1;38817 -1;40908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09499 B11520.203;18211 B11520.176;20104 B11520.145;20116 B11520.177;21096 B11520.147;27416 B11\
    520.178;28443 B11520.149;31293 B11520.179;31383 B11520.151;24863 B11520.180;28459 B11520.153;2\
    8473 B11520.181;31399 B11520.155;28448 B11520.182;37039 B11520.157;38276 B11520.183;38808 B115\
    20.159;27408 B11520.184;31301 B11520.161;28473 B11520.185;31399 B11520.163;31297 B11520.186;38\
    267 B11520.165;38276 B11520.204;38808 B11520.167;28453 B11520.188;38273 B11520.169;37052 B1152\
    0.189;38831 B11520.171;31389 B11520.190;38815 B11520.173;38817 B11520.191;40908 B11520.175"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-6539243) 33554432, degreeTerms% "09496 1;0\
    9498 -1;18212 -1;24857 -1;27416 -2;28443 -2;31293 -1;31383 -1;20108 -2;28460 -2;28448 -2;3\
    7039 -2;31297 -2;38267 -2;38276 -2;38808 -2;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;4\
    0908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09498 B11520.200;18212 B11520.205;24857 B11520.148;27416 B11520.178;28443 B11520.149;27416 B11\
    520.193;28443 B11520.150;31293 B11520.179;31383 B11520.151;20108 B11520.206;28460 B11520.156;2\
    8448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B115\
    20.159;20108 B11520.208;28460 B11520.164;31297 B11520.186;38267 B11520.165;28448 B11520.197;37\
    039 B11520.166;38276 B11520.204;38808 B11520.167;21099 B11520.209;31400 B11520.172;31389 B1152\
    0.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1371361) 33554432, degreeTerms% "09496 1;0\
    9497 -1;18206 -1;27399 -1;24863 -1;28459 -1;27408 -1;31301 -1;28473 -1;31399 -1;20108 -1;2\
    8460 -1;28448 -1;37039 -1;31297 -1;38267 -1;38276 -1;38808 -1;20111 -1;31302 -1;28453 -2;3\
    8273 -2;37052 -1;38831 -1;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;40908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09497 B11520.203;18206 B11520.211;27399 B11520.152;24863 B11520.180;28459 B11520.153;27408 B11\
    520.194;31301 B11520.154;28473 B11520.181;31399 B11520.155;20108 B11520.206;28460 B11520.156;2\
    8448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B115\
    20.159;20111 B11520.212;31302 B11520.168;28453 B11520.188;38273 B11520.169;28453 B11520.198;38\
    273 B11520.201;37052 B11520.189;38831 B11520.171;21099 B11520.209;31400 B11520.172;31389 B1152\
    0.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09496 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1371361) 33554432, degreeTerms% "09496 1;0\
    9497 -1;18206 -1;27399 -1;27408 -1;31301 -1;24863 -1;28459 -1;28473 -1;31399 -1;20108 -1;2\
    8460 -1;31297 -1;38267 -1;28448 -1;37039 -1;38276 -1;38808 -1;20111 -1;31302 -1;28453 -2;3\
    8273 -2;37052 -1;38831 -1;21099 -1;31400 -1;31389 -2;38815 -2;38817 -1;40908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09497 B11520.203;18206 B11520.211;27399 B11520.152;24863 B11520.180;28459 B11520.153;27408 B11\
    520.194;31301 B11520.154;28473 B11520.181;31399 B11520.155;20108 B11520.206;28460 B11520.156;2\
    8448 B11520.182;37039 B11520.157;31297 B11520.207;38267 B11520.158;38276 B11520.183;38808 B115\
    20.159;20111 B11520.212;31302 B11520.168;28453 B11520.188;38273 B11520.169;28453 B11520.198;38\
    273 B11520.201;37052 B11520.189;38831 B11520.171;21099 B11520.209;31400 B11520.172;31389 B1152\
    0.190;38815 B11520.173;31389 B11520.210;38815 B11520.202;38817 B11520.191;40908 B11520.175"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;0\
    9503 -1;18203 -1;20105 -1;20113 -1;21097 -1;24859 -1;28444 -3;28454 -2;31385 -3;27401 -1;3\
    1294 -2;37040 -1;38268 -3;38809 -2;27409 -1;31307 -1;28470 -1;31404 -1;37053 -1;38821 -3;3\
    8282 -1;40909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11\
    520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;3\
    1294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B115\
    20.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38\
    268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B1152\
    0.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;0\
    9503 -1;18203 -1;20105 -1;20113 -1;21097 -1;27401 -1;28444 -3;31294 -2;31385 -3;24859 -1;2\
    8454 -2;37040 -1;38268 -3;38809 -2;27409 -1;31307 -1;28470 -1;31404 -1;38282 -1;38821 -3;3\
    7053 -1;40909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11\
    520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;3\
    1294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B115\
    20.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38\
    268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B1152\
    0.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-7068881) 33554432, degreeTerms% "09501 1;0\
    9502 -1;18215 -1;20113 -2;21097 -1;27409 -2;28454 -2;31294 -2;31385 -2;31307 -1;38268 -2;3\
    8809 -1;24868 -1;28470 -4;31404 -2;37053 -2;38282 -2;38821 -4;40909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09502 B11520.215;18215 B11520.192;20113 B11520.146;20113 B11520.177;21097 B11520.147;27409 B11\
    520.216;28454 B11520.150;31294 B11520.179;31385 B11520.151;27409 B11520.194;31294 B11520.154;2\
    8454 B11520.181;31385 B11520.155;31307 B11520.207;38268 B11520.158;38268 B11520.217;38809 B115\
    20.159;24868 B11520.196;28470 B11520.162;28470 B11520.185;31404 B11520.163;28470 B11520.197;37\
    053 B11520.166;38282 B11520.187;38821 B11520.167;28470 B11520.198;38282 B11520.170;37053 B1152\
    0.218;38821 B11520.171;31404 B11520.210;38821 B11520.174;38821 B11520.191;40909 B11520.175"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11632
end
end

/- ENReplay.Batches.Degree.B0182 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 \
    -1;18203 -1;24859 -1;27401 -1;28444 -3;27409 -1;28454 -2;31294 -2;31385 -3;20105 -1;37040 -1;3\
    1307 -1;38268 -3;38809 -2;20113 -1;28470 -1;37053 -1;38282 -1;38821 -3;21097 -1;31404 -1;4090\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11\
    520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;3\
    1294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B115\
    20.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38\
    268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B1152\
    0.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1413977) 33554432, degreeTerms% "09501 1;09503 \
    -1;18203 -1;27401 -1;24859 -1;28444 -3;27409 -1;31294 -2;28454 -2;31385 -3;20105 -1;37040 -1;3\
    1307 -1;38268 -3;38809 -2;20113 -1;28470 -1;38282 -1;37053 -1;38821 -3;21097 -1;31404 -1;4090\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09503 B11520.143;18203 B11520.144;20105 B11520.145;20113 B11520.146;21097 B11520.147;24859 B11\
    520.148;28444 B11520.149;28454 B11520.150;31385 B11520.151;27401 B11520.152;28444 B11520.153;3\
    1294 B11520.154;31385 B11520.155;28444 B11520.156;37040 B11520.157;38268 B11520.158;38809 B115\
    20.159;27409 B11520.160;31307 B11520.161;28470 B11520.162;31404 B11520.163;28454 B11520.164;38\
    268 B11520.213;37053 B11520.166;38821 B11520.167;31294 B11520.168;38268 B11520.169;38282 B1152\
    0.170;38821 B11520.171;31385 B11520.172;38809 B11520.214;38821 B11520.174;40909 B11520.175"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09501 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-7068881) 33554432, degreeTerms% "09501 1;09502 \
    -1;18215 -1;27409 -2;31307 -1;24868 -1;28470 -4;31404 -2;20113 -2;28454 -2;31294 -2;38268 -2;3\
    7053 -2;38282 -2;38821 -4;21097 -1;31385 -2;38809 -1;40909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09502 B11520.215;18215 B11520.192;20113 B11520.146;20113 B11520.177;21097 B11520.147;27409 B11\
    520.216;28454 B11520.150;31294 B11520.179;31385 B11520.151;27409 B11520.194;31294 B11520.154;2\
    8454 B11520.181;31385 B11520.155;31307 B11520.207;38268 B11520.158;38268 B11520.217;38809 B115\
    20.159;24868 B11520.196;28470 B11520.162;28470 B11520.185;31404 B11520.163;28470 B11520.197;37\
    053 B11520.166;38282 B11520.187;38821 B11520.167;28470 B11520.198;38282 B11520.170;37053 B1152\
    0.218;38821 B11520.171;31404 B11520.210;38821 B11520.174;38821 B11520.191;40909 B11520.175"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6681897) 33554432, degreeTerms% "09504 1;09505 \
    -1;18204 -1;20106 -1;20114 -1;21098 -1;24862 -1;28446 -1;28455 -1;31386 -1;27402 -1;28451 -1;3\
    1296 -1;31388 -1;28461 -1;37042 -1;38269 -1;38810 -1;27405 -1;31304 -2;28469 -2;31401 -2;3827\
    9 -2;37054 -1;38822 -2;38272 -1;38814 -2;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09505 B11520.219;18204 B11520.144;20106 B11520.145;20114 B11520.146;21098 B11520.147;24862 B11\
    520.148;28446 B11520.149;28455 B11520.150;31386 B11520.151;27402 B11520.152;28451 B11520.153;3\
    1296 B11520.220;31388 B11520.221;28461 B11520.156;37042 B11520.157;38269 B11520.158;38810 B115\
    20.159;27405 B11520.160;31304 B11520.222;28469 B11520.162;31401 B11520.223;28469 B11520.164;38\
    279 B11520.165;37054 B11520.166;38822 B11520.167;31304 B11520.168;38272 B11520.224;38279 B1152\
    0.201;38814 B11520.171;31401 B11520.172;38814 B11520.173;38822 B11520.202;40910 B11520.175"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-771807) 4194304, degreeTerms% "09504 1;0950\
    6 -1;18205 -1;20106 -1;20107 -1;21098 -1;27407 -1;28446 -1;31295 -1;31386 -1;24860 -1;2845\
    1 -2;28447 -2;31388 -2;37042 -2;38275 -1;38810 -2;27402 -1;31304 -1;28461 -1;31401 -1;3129\
    6 -1;38279 -1;38269 -1;38822 -1;38272 -1;38814 -2;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09506 B11520.219;18205 B11520.225;20106 B11520.145;20107 B11520.177;21098 B11520.147;27407 B11\
    520.178;28446 B11520.149;31295 B11520.179;31386 B11520.151;24860 B11520.226;28451 B11520.153;2\
    8447 B11520.181;31388 B11520.221;28447 B11520.182;37042 B11520.157;38275 B11520.217;38810 B115\
    20.159;27402 B11520.184;31304 B11520.222;28461 B11520.185;31401 B11520.223;31296 B11520.186;38\
    279 B11520.165;38269 B11520.204;38822 B11520.167;28451 B11520.188;38272 B11520.224;37042 B1152\
    0.227;38814 B11520.171;31388 B11520.190;38814 B11520.173;38810 B11520.228;40910 B11520.175"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-11384389) 33554432, degreeTerms% "09504 1;0\
    9507 -1;18213 -1;20114 -1;20107 -1;21098 -1;27418 -1;28455 -2;31295 -2;31386 -2;27407 -1;3\
    1296 -1;28447 -1;31388 -1;38269 -2;38275 -1;38810 -2;24862 -1;28469 -1;28461 -1;31401 -1;3\
    7054 -1;38822 -2;28446 -1;38279 -1;37042 -1;38814 -1;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09507 B11520.219;18213 B11520.229;20114 B11520.146;20107 B11520.177;21098 B11520.147;27418 B11\
    520.193;28455 B11520.150;31295 B11520.179;31386 B11520.151;27407 B11520.194;31296 B11520.220;2\
    8447 B11520.181;31388 B11520.221;31295 B11520.195;38269 B11520.158;38275 B11520.217;38810 B115\
    20.159;24862 B11520.230;28469 B11520.162;28461 B11520.185;31401 B11520.223;28455 B11520.197;37\
    054 B11520.166;38269 B11520.204;38822 B11520.167;28446 B11520.198;38279 B11520.201;37042 B1152\
    0.227;38814 B11520.171;31386 B11520.199;38822 B11520.202;38810 B11520.228;40910 B11520.175"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-11384389) 33554432, degreeTerms% "09504 1;0\
    9507 -1;18213 -1;24862 -1;27407 -1;28446 -1;27418 -1;28455 -2;31295 -2;31386 -2;20107 -1;2\
    8461 -1;28447 -1;37042 -1;38269 -2;38275 -1;38810 -2;20114 -1;28469 -1;31296 -1;38279 -1;3\
    7054 -1;38822 -2;21098 -1;31401 -1;31388 -1;38814 -1;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09507 B11520.219;18213 B11520.229;20114 B11520.146;20107 B11520.177;21098 B11520.147;27418 B11\
    520.193;28455 B11520.150;31295 B11520.179;31386 B11520.151;27407 B11520.194;31296 B11520.220;2\
    8447 B11520.181;31388 B11520.221;31295 B11520.195;38269 B11520.158;38275 B11520.217;38810 B115\
    20.159;24862 B11520.230;28469 B11520.162;28461 B11520.185;31401 B11520.223;28455 B11520.197;37\
    054 B11520.166;38269 B11520.204;38822 B11520.167;28446 B11520.198;38279 B11520.201;37042 B1152\
    0.227;38814 B11520.171;31386 B11520.199;38822 B11520.202;38810 B11520.228;40910 B11520.175"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-771807) 4194304, degreeTerms% "09504 1;0950\
    6 -1;18205 -1;27402 -1;24860 -1;28451 -2;27407 -1;31296 -1;28447 -2;31388 -2;20107 -1;2846\
    1 -1;37042 -2;31295 -1;38269 -1;38275 -1;38810 -2;20106 -1;31304 -1;38272 -1;28446 -1;3827\
    9 -1;38814 -2;21098 -1;31401 -1;31386 -1;38822 -1;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09506 B11520.219;18205 B11520.225;20106 B11520.145;20107 B11520.177;21098 B11520.147;27407 B11\
    520.178;28446 B11520.149;31295 B11520.179;31386 B11520.151;24860 B11520.226;28451 B11520.153;2\
    8447 B11520.181;31388 B11520.221;28447 B11520.182;37042 B11520.157;38275 B11520.217;38810 B115\
    20.159;27402 B11520.184;31304 B11520.222;28461 B11520.185;31401 B11520.223;31296 B11520.186;38\
    279 B11520.165;38269 B11520.204;38822 B11520.167;28451 B11520.188;38272 B11520.224;37042 B1152\
    0.227;38814 B11520.171;31388 B11520.190;38814 B11520.173;38810 B11520.228;40910 B11520.175"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09504 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6681897) 33554432, degreeTerms% "09504 1;09505 \
    -1;18204 -1;27405 -1;27402 -1;31304 -2;24862 -1;28469 -2;28461 -1;31401 -2;20114 -1;31296 -1;3\
    8279 -2;28455 -1;37054 -1;38269 -1;38822 -2;20106 -1;28451 -1;38272 -1;28446 -1;37042 -1;3881\
    4 -2;21098 -1;31388 -1;31386 -1;38810 -1;40910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09505 B11520.219;18204 B11520.144;20106 B11520.145;20114 B11520.146;21098 B11520.147;24862 B11\
    520.148;28446 B11520.149;28455 B11520.150;31386 B11520.151;27402 B11520.152;28451 B11520.153;3\
    1296 B11520.220;31388 B11520.221;28461 B11520.156;37042 B11520.157;38269 B11520.158;38810 B115\
    20.159;27405 B11520.160;31304 B11520.222;28469 B11520.162;31401 B11520.223;28469 B11520.164;38\
    279 B11520.165;37054 B11520.166;38822 B11520.167;31304 B11520.168;38272 B11520.224;38279 B1152\
    0.201;38814 B11520.171;31401 B11520.172;38814 B11520.173;38822 B11520.202;40910 B11520.175"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-841363) 67108864, degreeTerms% "09508 1;09512 -\
    1;18216 -1;20117 -1;20135 -1;21100 -1;24886 -1;28478 -2;28533 -1;31407 -2;27419 -1;31310 -1;32\
    632 -1;37055 -1;38287 -1;38832 -1;27519 -1;31635 -1;29109 -1;31748 -1;34940 -1;38353 -2;37261 \
    -1;38966 -2;38256 -1;38875 -1;39183 -1;40938 -1;41042 -1;41105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09512 B11520.231;18216 B11520.232;20117 B11520.233;20135 B11520.234;21100 B11520.235;24886 B11\
    520.236;28478 B11520.237;28533 B11520.238;31407 B11520.239;27419 B11520.240;28478 B11520.241;3\
    1310 B11520.242;31407 B11520.243;32632 B11520.244;37055 B11520.245;38287 B11520.246;38832 B115\
    20.247;27519 B11520.248;31635 B11520.249;29109 B11520.250;31748 B11520.251;34940 B11520.252;38\
    353 B11520.253;37261 B11520.254;38966 B11520.255;38256 B11520.256;38353 B11520.257;38875 B1152\
    0.258;38966 B11520.259;39183 B11520.260;40938 B11520.261;41042 B11520.262;41105 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-841363) 67108864, degreeTerms% "09508 1;09512 \
    -1;18216 -1;20117 -1;20135 -1;21100 -1;27419 -1;28478 -2;31310 -1;31407 -2;24886 -1;28533 -1;3\
    2632 -1;37055 -1;38287 -1;38832 -1;27519 -1;31635 -1;29109 -1;31748 -1;38256 -1;38353 -2;3887\
    5 -1;38966 -2;34940 -1;37261 -1;39183 -1;40938 -1;41042 -1;41105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09512 B11520.231;18216 B11520.232;20117 B11520.233;20135 B11520.234;21100 B11520.235;24886 B11\
    520.236;28478 B11520.237;28533 B11520.238;31407 B11520.239;27419 B11520.240;28478 B11520.241;3\
    1310 B11520.242;31407 B11520.243;32632 B11520.244;37055 B11520.245;38287 B11520.246;38832 B115\
    20.247;27519 B11520.248;31635 B11520.249;29109 B11520.250;31748 B11520.251;34940 B11520.252;38\
    353 B11520.253;37261 B11520.254;38966 B11520.255;38256 B11520.256;38353 B11520.257;38875 B1152\
    0.258;38966 B11520.259;39183 B11520.260;40938 B11520.261;41042 B11520.262;41105 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1156087) 33554432, degreeTerms% "09508 1;0\
    9511 -1;18624 -1;20135 -2;21100 -1;28256 -2;28533 -2;31310 -2;31407 -2;38233 -1;38287 -2;3\
    8832 -1;27296 -1;29109 -2;31748 -1;37205 -2;37261 -2;38875 -2;38966 -2;40976 -1;41042 -2;4\
    1105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09511 B11520.264;18624 B11520.265;20135 B11520.234;20135 B11520.266;21100 B11520.235;28256 B11\
    520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;28256 B11520.269;31310 B11520.242;2\
    8533 B11520.270;31407 B11520.243;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B115\
    20.247;27296 B11520.273;29109 B11520.250;29109 B11520.274;31748 B11520.251;37205 B11520.275;37\
    261 B11520.254;38875 B11520.276;38966 B11520.255;37205 B11520.277;38875 B11520.258;37261 B1152\
    0.278;38966 B11520.259;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-771639) 67108864, degreeTerms% "09508 1;09510 \
    -1;22175 -1;24886 -1;27419 -1;28478 -1;28256 -1;28533 -1;31310 -1;31407 -1;23662 -1;32632 -2;3\
    7055 -1;38233 -1;38287 -2;38832 -1;28477 -1;34940 -1;38256 -1;38353 -1;37205 -1;37261 -1;3887\
    5 -1;38966 -1;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09510 B11520.231;22175 B11520.281;24886 B11520.236;27419 B11520.282;28478 B11520.237;28256 B11\
    520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;23662 B11520.283;32632 B11520.244;3\
    2632 B11520.284;37055 B11520.245;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B115\
    20.247;28477 B11520.285;34940 B11520.252;38256 B11520.286;38353 B11520.253;37205 B11520.275;37\
    261 B11520.254;38875 B11520.276;38966 B11520.255;33335 B11520.287;39183 B11520.260;39183 B1152\
    0.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-771639) 67108864, degreeTerms% "09508 1;09510 \
    -1;22175 -1;27419 -1;24886 -1;28478 -1;28256 -1;31310 -1;28533 -1;31407 -1;23662 -1;32632 -2;3\
    7055 -1;38233 -1;38287 -2;38832 -1;28477 -1;38256 -1;34940 -1;38353 -1;37205 -1;38875 -1;3726\
    1 -1;38966 -1;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09510 B11520.231;22175 B11520.281;24886 B11520.236;27419 B11520.282;28478 B11520.237;28256 B11\
    520.267;28533 B11520.238;31310 B11520.268;31407 B11520.239;23662 B11520.283;32632 B11520.244;3\
    2632 B11520.284;37055 B11520.245;38233 B11520.271;38287 B11520.246;38287 B11520.272;38832 B115\
    20.247;28477 B11520.285;34940 B11520.252;38256 B11520.286;38353 B11520.253;37205 B11520.275;37\
    261 B11520.254;38875 B11520.276;38966 B11520.255;33335 B11520.287;39183 B11520.260;39183 B1152\
    0.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09508 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-718235) 67108864, degreeTerms% "09508 1;09509 \
    -1;25637 -1;27519 -2;31635 -1;27296 -1;29109 -2;31748 -1;28477 -2;34940 -2;38256 -2;38353 -2;3\
    7205 -2;37261 -2;38875 -2;38966 -2;33335 -1;39183 -2;40938 -1;40976 -1;41042 -2;41105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09509 B11520.264;25637 B11520.289;27519 B11520.248;27519 B11520.290;31635 B11520.249;27296 B11\
    520.273;29109 B11520.250;29109 B11520.274;31748 B11520.251;28477 B11520.285;34940 B11520.252;3\
    8256 B11520.286;38353 B11520.253;37205 B11520.275;37261 B11520.254;38875 B11520.276;38966 B115\
    20.255;28477 B11520.291;38256 B11520.256;34940 B11520.292;38353 B11520.257;37205 B11520.277;38\
    875 B11520.258;37261 B11520.278;38966 B11520.259;33335 B11520.287;39183 B11520.260;39183 B1152\
    0.288;40938 B11520.261;40976 B11520.279;41042 B11520.262;41042 B11520.280;41105 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2465469) 33554432, degreeTerms% "09513 1;0\
    9519 -1;18217 -1;20118 -1;20137 -1;21102 -1;24887 -1;28480 -1;28536 -1;31409 -1;27420 -1;2\
    8482 -1;31313 -1;31412 -1;32617 -1;37056 -1;38289 -1;38834 -1;27521 -1;31637 -1;29112 -1;3\
    1751 -1;34935 -1;38356 -1;37263 -1;38968 -1;38262 -1;38360 -1;38884 -1;38975 -1;39158 -1;4\
    0939 -1;41043 -1;41106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09519 B11520.264;18217 B11520.232;20118 B11520.233;20137 B11520.234;21102 B11520.235;24887 B11\
    520.236;28480 B11520.237;28536 B11520.238;31409 B11520.239;27420 B11520.240;28482 B11520.241;3\
    1313 B11520.242;31412 B11520.243;32617 B11520.244;37056 B11520.245;38289 B11520.246;38834 B115\
    20.247;27521 B11520.248;31637 B11520.249;29112 B11520.250;31751 B11520.251;34935 B11520.252;38\
    356 B11520.253;37263 B11520.254;38968 B11520.255;38262 B11520.256;38360 B11520.257;38884 B1152\
    0.258;38975 B11520.259;39158 B11520.260;40939 B11520.261;41043 B11520.262;41106 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1006073) 16777216, degreeTerms% "09513 1;09\
    518 -1;18220 -1;20118 -1;20140 -1;21102 -1;27423 -1;28480 -1;31311 -1;31409 -1;24890 -1;28\
    482 -1;28540 -1;31412 -1;32593 -1;37056 -1;38291 -1;38834 -1;27526 -1;31637 -1;29114 -1;31\
    751 -1;38258 -1;38356 -1;38877 -1;38968 -1;34943 -1;38360 -1;37269 -1;38975 -1;39141 -1;40\
    939 -1;41045 -1;41106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09518 B11520.264;18220 B11520.293;20118 B11520.233;20140 B11520.266;21102 B11520.235;27423 B11\
    520.282;28480 B11520.237;31311 B11520.268;31409 B11520.239;24890 B11520.294;28482 B11520.241;2\
    8540 B11520.270;31412 B11520.243;32593 B11520.284;37056 B11520.245;38291 B11520.272;38834 B115\
    20.247;27526 B11520.290;31637 B11520.249;29114 B11520.274;31751 B11520.251;38258 B11520.286;38\
    356 B11520.253;38877 B11520.276;38968 B11520.255;34943 B11520.292;38360 B11520.257;37269 B1152\
    0.278;38975 B11520.259;39141 B11520.288;40939 B11520.261;41045 B11520.280;41106 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4578943) 67108864, degreeTerms% "09513 1;09\
    517 -1;18626 -1;20137 -1;20140 -1;21102 -1;28258 -1;28536 -1;31311 -1;31409 -1;28262 -1;31\
    313 -1;28540 -1;31412 -1;38234 -1;38289 -1;38291 -1;38834 -1;27298 -1;29112 -1;29114 -1;31\
    751 -1;37207 -1;37263 -1;38877 -1;38968 -1;37213 -1;38884 -1;37269 -1;38975 -1;40977 -1;41\
    043 -1;41045 -1;41106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09517 B11520.264;18626 B11520.265;20137 B11520.234;20140 B11520.266;21102 B11520.235;28258 B11\
    520.267;28536 B11520.238;31311 B11520.268;31409 B11520.239;28262 B11520.269;31313 B11520.242;2\
    8540 B11520.270;31412 B11520.243;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B115\
    20.247;27298 B11520.273;29112 B11520.250;29114 B11520.274;31751 B11520.251;37207 B11520.275;37\
    263 B11520.254;38877 B11520.276;38968 B11520.255;37213 B11520.277;38884 B11520.258;37269 B1152\
    0.278;38975 B11520.259;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4110071) 67108864, degreeTerms% "09513 1;09\
    516 -1;22168 -1;24887 -1;27423 -1;28480 -1;28258 -1;28536 -1;31311 -1;31409 -1;23652 -1;32\
    617 -1;32593 -1;37056 -1;38234 -1;38289 -1;38291 -1;38834 -1;28474 -1;34935 -1;38258 -1;38\
    356 -1;37207 -1;37263 -1;38877 -1;38968 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41\
    043 -1;41045 -1;41106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09516 B11520.264;22168 B11520.281;24887 B11520.236;27423 B11520.282;28480 B11520.237;28258 B11\
    520.267;28536 B11520.238;31311 B11520.268;31409 B11520.239;23652 B11520.295;32617 B11520.244;3\
    2593 B11520.284;37056 B11520.245;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B115\
    20.247;28474 B11520.285;34935 B11520.252;38258 B11520.286;38356 B11520.253;37207 B11520.275;37\
    263 B11520.254;38877 B11520.276;38968 B11520.255;33314 B11520.296;39158 B11520.260;39141 B1152\
    0.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-790761) 16777216, degreeTerms% "09513 1;09515 -\
    1;22150 -1;27420 -1;24890 -1;28482 -1;28262 -1;31313 -1;28540 -1;31412 -1;23652 -1;32617 -1;32\
    593 -1;37056 -1;38234 -1;38289 -1;38291 -1;38834 -1;28441 -1;38262 -1;34943 -1;38360 -1;37213 \
    -1;38884 -1;37269 -1;38975 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41043 -1;41045 -1;4\
    1106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09515 B11520.264;22150 B11520.297;27420 B11520.240;24890 B11520.294;28482 B11520.241;28262 B11\
    520.269;31313 B11520.242;28540 B11520.270;31412 B11520.243;23652 B11520.295;32617 B11520.244;3\
    2593 B11520.284;37056 B11520.245;38234 B11520.271;38289 B11520.246;38291 B11520.272;38834 B115\
    20.247;28441 B11520.291;38262 B11520.256;34943 B11520.292;38360 B11520.257;37213 B11520.277;38\
    884 B11520.258;37269 B11520.278;38975 B11520.259;33314 B11520.296;39158 B11520.260;39141 B1152\
    0.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09513 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5388109) 67108864, degreeTerms% "09513 1;09\
    514 -1;25638 -1;27521 -1;27526 -1;31637 -1;27298 -1;29112 -1;29114 -1;31751 -1;28474 -1;34\
    935 -1;38258 -1;38356 -1;37207 -1;37263 -1;38877 -1;38968 -1;28441 -1;38262 -1;34943 -1;38\
    360 -1;37213 -1;38884 -1;37269 -1;38975 -1;33314 -1;39158 -1;39141 -1;40939 -1;40977 -1;41\
    043 -1;41045 -1;41106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09514 B11520.264;25638 B11520.289;27521 B11520.248;27526 B11520.290;31637 B11520.249;27298 B11\
    520.273;29112 B11520.250;29114 B11520.274;31751 B11520.251;28474 B11520.285;34935 B11520.252;3\
    8258 B11520.286;38356 B11520.253;37207 B11520.275;37263 B11520.254;38877 B11520.276;38968 B115\
    20.255;28441 B11520.291;38262 B11520.256;34943 B11520.292;38360 B11520.257;37213 B11520.277;38\
    884 B11520.258;37269 B11520.278;38975 B11520.259;33314 B11520.296;39158 B11520.260;39141 B1152\
    0.288;40939 B11520.261;40977 B11520.279;41043 B11520.262;41045 B11520.280;41106 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2196783) 67108864, degreeTerms% "09520 1;09\
    526 -1;18218 -1;20119 -1;20136 -1;21103 -1;24888 -1;28481 -1;28535 -1;31410 -1;27422 -1;28\
    484 -1;31314 -1;31413 -1;32633 -1;37058 -1;38290 -1;38835 -1;27511 -1;31636 -1;29110 -1;31\
    750 -1;34929 -1;38355 -1;37262 -1;38967 -1;38263 -1;38361 -1;38885 -1;38976 -1;39176 -1;40\
    940 -1;41044 -1;41107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09526 B11520.264;18218 B11520.232;20119 B11520.233;20136 B11520.234;21103 B11520.235;24888 B11\
    520.236;28481 B11520.237;28535 B11520.238;31410 B11520.239;27422 B11520.240;28484 B11520.241;3\
    1314 B11520.242;31413 B11520.243;32633 B11520.244;37058 B11520.245;38290 B11520.246;38835 B115\
    20.247;27511 B11520.248;31636 B11520.249;29110 B11520.250;31750 B11520.251;34929 B11520.252;38\
    355 B11520.253;37262 B11520.254;38967 B11520.255;38263 B11520.256;38361 B11520.257;38885 B1152\
    0.258;38976 B11520.259;39176 B11520.260;40940 B11520.261;41044 B11520.262;41107 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-765257) 16777216, degreeTerms% "09520 1;09525 -\
    1;18221 -1;20119 -1;20141 -1;21103 -1;27424 -1;28481 -1;31312 -1;31410 -1;24893 -1;28484 -1;28\
    541 -1;31413 -1;32635 -1;37058 -1;38292 -1;38835 -1;27524 -1;31636 -1;29113 -1;31750 -1;38257 \
    -1;38355 -1;38876 -1;38967 -1;34945 -1;38361 -1;37270 -1;38976 -1;39185 -1;40940 -1;41046 -1;4\
    1107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09525 B11520.264;18221 B11520.293;20119 B11520.233;20141 B11520.266;21103 B11520.235;27424 B11\
    520.282;28481 B11520.237;31312 B11520.268;31410 B11520.239;24893 B11520.294;28484 B11520.241;2\
    8541 B11520.270;31413 B11520.243;32635 B11520.284;37058 B11520.245;38292 B11520.272;38835 B115\
    20.247;27524 B11520.290;31636 B11520.249;29113 B11520.274;31750 B11520.251;38257 B11520.286;38\
    355 B11520.253;38876 B11520.276;38967 B11520.255;34945 B11520.292;38361 B11520.257;37270 B1152\
    0.278;38976 B11520.259;39185 B11520.288;40940 B11520.261;41046 B11520.280;41107 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5102973) 67108864, degreeTerms% "09520 1;09\
    524 -1;18625 -1;20136 -1;20141 -1;21103 -1;28257 -1;28535 -1;31312 -1;31410 -1;28263 -1;31\
    314 -1;28541 -1;31413 -1;38235 -1;38290 -1;38292 -1;38835 -1;27297 -1;29110 -1;29113 -1;31\
    750 -1;37206 -1;37262 -1;38876 -1;38967 -1;37214 -1;38885 -1;37270 -1;38976 -1;40978 -1;41\
    044 -1;41046 -1;41107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09524 B11520.264;18625 B11520.265;20136 B11520.234;20141 B11520.266;21103 B11520.235;28257 B11\
    520.267;28535 B11520.238;31312 B11520.268;31410 B11520.239;28263 B11520.269;31314 B11520.242;2\
    8541 B11520.270;31413 B11520.243;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B115\
    20.247;27297 B11520.273;29110 B11520.250;29113 B11520.274;31750 B11520.251;37206 B11520.298;37\
    262 B11520.254;38876 B11520.276;38967 B11520.255;37214 B11520.277;38885 B11520.258;37270 B1152\
    0.278;38976 B11520.259;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2289777) 33554432, degreeTerms% "09520 1;09\
    523 -1;22176 -1;24888 -1;27424 -1;28481 -1;28257 -1;28535 -1;31312 -1;31410 -1;23663 -1;32\
    633 -1;32635 -1;37058 -1;38235 -1;38290 -1;38292 -1;38835 -1;28462 -1;34929 -1;38257 -1;38\
    355 -1;37206 -1;37262 -1;38876 -1;38967 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;41\
    044 -1;41046 -1;41107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09523 B11520.264;22176 B11520.281;24888 B11520.236;27424 B11520.282;28481 B11520.237;28257 B11\
    520.267;28535 B11520.238;31312 B11520.268;31410 B11520.239;23663 B11520.283;32633 B11520.244;3\
    2635 B11520.284;37058 B11520.245;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B115\
    20.247;28462 B11520.285;34929 B11520.252;38257 B11520.286;38355 B11520.253;37206 B11520.298;37\
    262 B11520.254;38876 B11520.276;38967 B11520.255;33332 B11520.287;39176 B11520.260;39185 B1152\
    0.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-954069) 33554432, degreeTerms% "09520 1;09522 -\
    1;22177 -1;27422 -1;24893 -1;28484 -1;28263 -1;31314 -1;28541 -1;31413 -1;23663 -1;32633 -1;32\
    635 -1;37058 -1;38235 -1;38290 -1;38292 -1;38835 -1;28467 -1;38263 -1;34945 -1;38361 -1;37214 \
    -1;38885 -1;37270 -1;38976 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;41044 -1;41046 -1;4\
    1107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09522 B11520.264;22177 B11520.297;27422 B11520.240;24893 B11520.294;28484 B11520.241;28263 B11\
    520.269;31314 B11520.242;28541 B11520.270;31413 B11520.243;23663 B11520.283;32633 B11520.244;3\
    2635 B11520.284;37058 B11520.245;38235 B11520.271;38290 B11520.246;38292 B11520.272;38835 B115\
    20.247;28467 B11520.291;38263 B11520.256;34945 B11520.292;38361 B11520.257;37214 B11520.277;38\
    885 B11520.258;37270 B11520.278;38976 B11520.259;33332 B11520.287;39176 B11520.260;39185 B1152\
    0.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09520 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2597985) 33554432, degreeTerms% "09520 1;0\
    9521 -1;25625 -1;27511 -1;27524 -1;31636 -1;27297 -1;29110 -1;29113 -1;31750 -1;28462 -1;3\
    4929 -1;38257 -1;38355 -1;37206 -1;37262 -1;38876 -1;38967 -1;28467 -1;38263 -1;34945 -1;3\
    8361 -1;37214 -1;38885 -1;37270 -1;38976 -1;33332 -1;39176 -1;39185 -1;40940 -1;40978 -1;4\
    1044 -1;41046 -1;41107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09521 B11520.264;25625 B11520.289;27511 B11520.248;27524 B11520.290;31636 B11520.249;27297 B11\
    520.273;29110 B11520.250;29113 B11520.274;31750 B11520.251;28462 B11520.285;34929 B11520.252;3\
    8257 B11520.286;38355 B11520.253;37206 B11520.298;37262 B11520.254;38876 B11520.276;38967 B115\
    20.255;28467 B11520.291;38263 B11520.256;34945 B11520.292;38361 B11520.257;37214 B11520.277;38\
    885 B11520.258;37270 B11520.278;38976 B11520.259;33332 B11520.287;39176 B11520.260;39185 B1152\
    0.288;40940 B11520.261;40978 B11520.279;41044 B11520.262;41046 B11520.280;41107 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2182563) 67108864, degreeTerms% "09527 1;0\
    9533 -1;18222 -1;20120 -1;20138 -1;21105 -1;24891 -1;28485 -1;28537 -1;31415 -1;27427 -1;2\
    8486 -1;31316 -1;31416 -1;32610 -1;37060 -1;38296 -1;38838 -1;27522 -1;31629 -1;29094 -1;3\
    1740 -1;34942 -1;38357 -1;37265 -1;38970 -1;38260 -1;38358 -1;38880 -1;38971 -1;39150 -1;4\
    0941 -1;41047 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09533 B11520.264;18222 B11520.232;20120 B11520.233;20138 B11520.234;21105 B11520.235;24891 B11\
    520.236;28485 B11520.237;28537 B11520.238;31415 B11520.239;27427 B11520.240;28486 B11520.241;3\
    1316 B11520.242;31416 B11520.243;32610 B11520.244;37060 B11520.245;38296 B11520.246;38838 B115\
    20.247;27522 B11520.248;31629 B11520.249;29094 B11520.250;31740 B11520.251;34942 B11520.252;38\
    357 B11520.253;37265 B11520.254;38970 B11520.255;38260 B11520.256;38358 B11520.257;38880 B1152\
    0.258;38971 B11520.259;39150 B11520.260;40941 B11520.261;41047 B11520.262;41108 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3824633) 67108864, degreeTerms% "09527 1;0\
    9532 -1;18223 -1;20120 -1;20139 -1;21105 -1;27425 -1;28485 -1;31315 -1;31415 -1;24894 -1;2\
    8486 -1;28539 -1;31416 -1;32628 -1;37060 -1;38297 -1;38838 -1;27523 -1;31629 -1;29102 -1;3\
    1740 -1;38259 -1;38357 -1;38879 -1;38970 -1;34947 -1;38358 -1;37266 -1;38971 -1;39171 -1;4\
    0941 -1;41048 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09532 B11520.264;18223 B11520.293;20120 B11520.233;20139 B11520.266;21105 B11520.235;27425 B11\
    520.282;28485 B11520.237;31315 B11520.268;31415 B11520.239;24894 B11520.294;28486 B11520.241;2\
    8539 B11520.270;31416 B11520.243;32628 B11520.284;37060 B11520.245;38297 B11520.272;38838 B115\
    20.247;27523 B11520.290;31629 B11520.249;29102 B11520.274;31740 B11520.251;38259 B11520.286;38\
    357 B11520.253;38879 B11520.276;38970 B11520.255;34947 B11520.292;38358 B11520.257;37266 B1152\
    0.278;38971 B11520.259;39171 B11520.288;40941 B11520.261;41048 B11520.280;41108 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1108761) 67108864, degreeTerms% "09527 1;0\
    9531 -1;18615 -1;20138 -1;20139 -1;21105 -1;28259 -1;28537 -1;31315 -1;31415 -1;28261 -1;3\
    1316 -1;28539 -1;31416 -1;38237 -1;38296 -1;38297 -1;38838 -1;27293 -1;29094 -1;29102 -1;3\
    1740 -1;37209 -1;37265 -1;38879 -1;38970 -1;37210 -1;38880 -1;37266 -1;38971 -1;40979 -1;4\
    1047 -1;41048 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09531 B11520.264;18615 B11520.265;20138 B11520.234;20139 B11520.266;21105 B11520.235;28259 B11\
    520.267;28537 B11520.238;31315 B11520.268;31415 B11520.239;28261 B11520.269;31316 B11520.242;2\
    8539 B11520.270;31416 B11520.243;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B115\
    20.247;27293 B11520.299;29094 B11520.250;29102 B11520.274;31740 B11520.251;37209 B11520.275;37\
    265 B11520.254;38879 B11520.276;38970 B11520.255;37210 B11520.277;38880 B11520.258;37266 B1152\
    0.278;38971 B11520.259;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6794995) 67108864, degreeTerms% "09527 1;0\
    9530 -1;22157 -1;24891 -1;27425 -1;28485 -1;28259 -1;28537 -1;31315 -1;31415 -1;23659 -1;3\
    2610 -1;32628 -1;37060 -1;38237 -1;38296 -1;38297 -1;38838 -1;28449 -1;34942 -1;38259 -1;3\
    8357 -1;37209 -1;37265 -1;38879 -1;38970 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;4\
    1047 -1;41048 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09530 B11520.264;22157 B11520.281;24891 B11520.236;27425 B11520.282;28485 B11520.237;28259 B11\
    520.267;28537 B11520.238;31315 B11520.268;31415 B11520.239;23659 B11520.283;32610 B11520.244;3\
    2628 B11520.284;37060 B11520.245;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B115\
    20.247;28449 B11520.285;34942 B11520.252;38259 B11520.286;38357 B11520.253;37209 B11520.275;37\
    265 B11520.254;38879 B11520.276;38970 B11520.255;33328 B11520.287;39150 B11520.260;39171 B1152\
    0.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-8614323) 67108864, degreeTerms% "09527 1;0\
    9529 -1;22172 -1;27427 -1;24894 -1;28486 -1;28261 -1;31316 -1;28539 -1;31416 -1;23659 -1;3\
    2610 -1;32628 -1;37060 -1;38237 -1;38296 -1;38297 -1;38838 -1;28476 -1;38260 -1;34947 -1;3\
    8358 -1;37210 -1;38880 -1;37266 -1;38971 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;4\
    1047 -1;41048 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09529 B11520.264;22172 B11520.297;27427 B11520.240;24894 B11520.294;28486 B11520.241;28261 B11\
    520.269;31316 B11520.242;28539 B11520.270;31416 B11520.243;23659 B11520.283;32610 B11520.244;3\
    2628 B11520.284;37060 B11520.245;38237 B11520.271;38296 B11520.246;38297 B11520.272;38838 B115\
    20.247;28476 B11520.291;38260 B11520.256;34947 B11520.292;38358 B11520.257;37210 B11520.277;38\
    880 B11520.258;37266 B11520.278;38971 B11520.259;33328 B11520.287;39150 B11520.260;39171 B1152\
    0.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09527 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4015777) 33554432, degreeTerms% "09527 1;09\
    528 -1;25634 -1;27522 -1;27523 -1;31629 -1;27293 -1;29094 -1;29102 -1;31740 -1;28449 -1;34\
    942 -1;38259 -1;38357 -1;37209 -1;37265 -1;38879 -1;38970 -1;28476 -1;38260 -1;34947 -1;38\
    358 -1;37210 -1;38880 -1;37266 -1;38971 -1;33328 -1;39150 -1;39171 -1;40941 -1;40979 -1;41\
    047 -1;41048 -1;41108 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09528 B11520.264;25634 B11520.289;27522 B11520.248;27523 B11520.290;31629 B11520.249;27293 B11\
    520.299;29094 B11520.250;29102 B11520.274;31740 B11520.251;28449 B11520.285;34942 B11520.252;3\
    8259 B11520.286;38357 B11520.253;37209 B11520.275;37265 B11520.254;38879 B11520.276;38970 B115\
    20.255;28476 B11520.291;38260 B11520.256;34947 B11520.292;38358 B11520.257;37210 B11520.277;38\
    880 B11520.258;37266 B11520.278;38971 B11520.259;33328 B11520.287;39150 B11520.260;39171 B1152\
    0.288;40941 B11520.261;40979 B11520.279;41047 B11520.262;41048 B11520.280;41108 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (842555) 33554432, degreeTerms% "09534 1;0954\
    0 -1;18224 -1;20121 -1;20148 -1;21115 -1;24895 -1;28497 -1;28560 -1;31428 -1;27419 -1;2851\
    2 -1;31331 -1;31452 -1;32614 -1;37061 -1;38308 -1;38850 -1;27534 -1;31646 -1;29127 -1;3176\
    5 -1;34934 -1;38371 -1;37280 -1;38987 -1;38256 -1;38389 -1;38909 -1;39029 -1;39153 -1;4094\
    2 -1;41049 -1;41109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09540 B11520.264;18224 B11520.232;20121 B11520.233;20148 B11520.234;21115 B11520.235;24895 B11\
    520.236;28497 B11520.237;28560 B11520.238;31428 B11520.239;27419 B11520.300;28512 B11520.241;3\
    1331 B11520.242;31452 B11520.243;32614 B11520.244;37061 B11520.245;38308 B11520.246;38850 B115\
    20.247;27534 B11520.248;31646 B11520.249;29127 B11520.250;31765 B11520.251;34934 B11520.252;38\
    371 B11520.253;37280 B11520.254;38987 B11520.255;38256 B11520.301;38389 B11520.257;38909 B1152\
    0.302;39029 B11520.259;39153 B11520.260;40942 B11520.261;41049 B11520.262;41109 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (555207) 67108864, degreeTerms% "09534 1;0953\
    9 -1;18242 -1;20121 -1;20163 -1;21115 -1;27435 -1;28497 -1;31318 -1;31428 -1;24916 -1;2851\
    2 -1;28582 -1;31452 -1;32587 -1;37061 -1;38325 -1;38850 -1;27554 -1;31646 -1;29134 -1;3176\
    5 -1;38274 -1;38371 -1;38895 -1;38987 -1;34952 -1;38389 -1;37313 -1;39029 -1;39134 -1;4094\
    2 -1;41060 -1;41109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09539 B11520.264;18242 B11520.293;20121 B11520.233;20163 B11520.266;21115 B11520.235;27435 B11\
    520.282;28497 B11520.237;31318 B11520.268;31428 B11520.239;24916 B11520.294;28512 B11520.241;2\
    8582 B11520.270;31452 B11520.243;32587 B11520.284;37061 B11520.245;38325 B11520.272;38850 B115\
    20.247;27554 B11520.290;31646 B11520.249;29134 B11520.274;31765 B11520.251;38274 B11520.286;38\
    371 B11520.253;38895 B11520.276;38987 B11520.255;34952 B11520.292;38389 B11520.257;37313 B1152\
    0.278;39029 B11520.259;39134 B11520.288;40942 B11520.261;41060 B11520.280;41109 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5117075) 33554432, degreeTerms% "09534 1;09\
    538 -1;18631 -1;20148 -1;20163 -1;21115 -1;28272 -1;28560 -1;31318 -1;31428 -1;28277 -1;31\
    331 -1;28582 -1;31452 -1;38238 -1;38308 -1;38325 -1;38850 -1;27300 -1;29127 -1;29134 -1;31\
    765 -1;37215 -1;37280 -1;38895 -1;38987 -1;37223 -1;38909 -1;37313 -1;39029 -1;40980 -1;41\
    049 -1;41060 -1;41109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09538 B11520.264;18631 B11520.265;20148 B11520.234;20163 B11520.266;21115 B11520.235;28272 B11\
    520.267;28560 B11520.238;31318 B11520.268;31428 B11520.239;28277 B11520.269;31331 B11520.242;2\
    8582 B11520.270;31452 B11520.243;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B115\
    20.247;27300 B11520.273;29127 B11520.250;29134 B11520.274;31765 B11520.251;37215 B11520.298;37\
    280 B11520.254;38895 B11520.276;38987 B11520.255;37223 B11520.303;38909 B11520.302;37313 B1152\
    0.278;39029 B11520.259;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-325001) 33554432, degreeTerms% "09534 1;09537 -\
    1;22166 -1;24895 -1;27435 -1;28497 -1;28272 -1;28560 -1;31318 -1;31428 -1;23648 -1;32614 -1;32\
    587 -1;37061 -1;38238 -1;38308 -1;38325 -1;38850 -1;28472 -1;34934 -1;38274 -1;38371 -1;37215 \
    -1;37280 -1;38895 -1;38987 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41049 -1;41060 -1;4\
    1109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09537 B11520.264;22166 B11520.281;24895 B11520.236;27435 B11520.282;28497 B11520.237;28272 B11\
    520.267;28560 B11520.238;31318 B11520.268;31428 B11520.239;23648 B11520.295;32614 B11520.244;3\
    2587 B11520.284;37061 B11520.245;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B115\
    20.247;28472 B11520.285;34934 B11520.252;38274 B11520.286;38371 B11520.253;37215 B11520.298;37\
    280 B11520.254;38895 B11520.276;38987 B11520.255;33305 B11520.296;39153 B11520.260;39134 B1152\
    0.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1310593) 67108864, degreeTerms% "09534 1;09\
    536 -1;22145 -1;27419 -1;24916 -1;28512 -1;28277 -1;31331 -1;28582 -1;31452 -1;23648 -1;32\
    614 -1;32587 -1;37061 -1;38238 -1;38308 -1;38325 -1;38850 -1;28433 -1;38256 -1;34952 -1;38\
    389 -1;37223 -1;38909 -1;37313 -1;39029 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41\
    049 -1;41060 -1;41109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09536 B11520.264;22145 B11520.297;27419 B11520.300;24916 B11520.294;28512 B11520.241;28277 B11\
    520.269;31331 B11520.242;28582 B11520.270;31452 B11520.243;23648 B11520.295;32614 B11520.244;3\
    2587 B11520.284;37061 B11520.245;38238 B11520.271;38308 B11520.246;38325 B11520.272;38850 B115\
    20.247;28433 B11520.291;38256 B11520.301;34952 B11520.292;38389 B11520.257;37223 B11520.303;38\
    909 B11520.302;37313 B11520.278;39029 B11520.259;33305 B11520.296;39153 B11520.260;39134 B1152\
    0.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09534 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2780827) 33554432, degreeTerms% "09534 1;09\
    535 -1;25639 -1;27534 -1;27554 -1;31646 -1;27300 -1;29127 -1;29134 -1;31765 -1;28472 -1;34\
    934 -1;38274 -1;38371 -1;37215 -1;37280 -1;38895 -1;38987 -1;28433 -1;38256 -1;34952 -1;38\
    389 -1;37223 -1;38909 -1;37313 -1;39029 -1;33305 -1;39153 -1;39134 -1;40942 -1;40980 -1;41\
    049 -1;41060 -1;41109 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09535 B11520.264;25639 B11520.289;27534 B11520.248;27554 B11520.290;31646 B11520.249;27300 B11\
    520.273;29127 B11520.250;29134 B11520.274;31765 B11520.251;28472 B11520.285;34934 B11520.252;3\
    8274 B11520.286;38371 B11520.253;37215 B11520.298;37280 B11520.254;38895 B11520.276;38987 B115\
    20.255;28433 B11520.291;38256 B11520.301;34952 B11520.292;38389 B11520.257;37223 B11520.303;38\
    909 B11520.302;37313 B11520.278;39029 B11520.259;33305 B11520.296;39153 B11520.260;39134 B1152\
    0.288;40942 B11520.261;40980 B11520.279;41049 B11520.262;41060 B11520.280;41109 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-401893) 67108864, degreeTerms% "09541 1;09547 -\
    1;18225 -1;20122 -1;20143 -1;21116 -1;24896 -1;28498 -1;28553 -1;31429 -1;27421 -1;28514 -1;31\
    333 -1;31453 -1;32618 -1;37063 -1;38309 -1;38851 -1;27513 -1;31641 -1;29118 -1;31761 -1;34928 \
    -1;38365 -1;37272 -1;38978 -1;38261 -1;38390 -1;38906 -1;39030 -1;39156 -1;40943 -1;41050 -1;4\
    1110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09547 B11520.264;18225 B11520.232;20122 B11520.233;20143 B11520.234;21116 B11520.235;24896 B11\
    520.236;28498 B11520.237;28553 B11520.238;31429 B11520.239;27421 B11520.300;28514 B11520.241;3\
    1333 B11520.242;31453 B11520.243;32618 B11520.244;37063 B11520.245;38309 B11520.246;38851 B115\
    20.247;27513 B11520.248;31641 B11520.249;29118 B11520.250;31761 B11520.251;34928 B11520.252;38\
    365 B11520.253;37272 B11520.254;38978 B11520.255;38261 B11520.301;38390 B11520.257;38906 B1152\
    0.302;39030 B11520.259;39156 B11520.260;40943 B11520.261;41050 B11520.262;41110 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1470191) 67108864, degreeTerms% "09541 1;09\
    546 -1;18243 -1;20122 -1;20164 -1;21116 -1;27436 -1;28498 -1;31319 -1;31429 -1;24919 -1;28\
    514 -1;28583 -1;31453 -1;32596 -1;37063 -1;38326 -1;38851 -1;27551 -1;31641 -1;29132 -1;31\
    761 -1;38267 -1;38365 -1;38887 -1;38978 -1;34954 -1;38390 -1;37314 -1;39030 -1;39143 -1;40\
    943 -1;41061 -1;41110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09546 B11520.264;18243 B11520.293;20122 B11520.233;20164 B11520.266;21116 B11520.235;27436 B11\
    520.282;28498 B11520.237;31319 B11520.268;31429 B11520.239;24919 B11520.294;28514 B11520.241;2\
    8583 B11520.270;31453 B11520.243;32596 B11520.284;37063 B11520.245;38326 B11520.272;38851 B115\
    20.247;27551 B11520.290;31641 B11520.249;29132 B11520.274;31761 B11520.251;38267 B11520.286;38\
    365 B11520.253;38887 B11520.276;38978 B11520.255;34954 B11520.292;38390 B11520.257;37314 B1152\
    0.278;39030 B11520.259;39143 B11520.288;40943 B11520.261;41061 B11520.280;41110 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4611669) 67108864, degreeTerms% "09541 1;09\
    545 -1;18628 -1;20143 -1;20164 -1;21116 -1;28266 -1;28553 -1;31319 -1;31429 -1;28278 -1;31\
    333 -1;28583 -1;31453 -1;38239 -1;38309 -1;38326 -1;38851 -1;27298 -1;29118 -1;29132 -1;31\
    761 -1;37207 -1;37272 -1;38887 -1;38978 -1;37221 -1;38906 -1;37314 -1;39030 -1;40981 -1;41\
    050 -1;41061 -1;41110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09545 B11520.264;18628 B11520.265;20143 B11520.234;20164 B11520.266;21116 B11520.235;28266 B11\
    520.267;28553 B11520.238;31319 B11520.268;31429 B11520.239;28278 B11520.269;31333 B11520.242;2\
    8583 B11520.270;31453 B11520.243;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B115\
    20.247;27298 B11520.299;29118 B11520.250;29132 B11520.274;31761 B11520.251;37207 B11520.298;37\
    272 B11520.254;38887 B11520.276;38978 B11520.255;37221 B11520.304;38906 B11520.302;37314 B1152\
    0.278;39030 B11520.259;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1375021) 67108864, degreeTerms% "09541 1;0\
    9544 -1;22169 -1;24896 -1;27436 -1;28498 -1;28266 -1;28553 -1;31319 -1;31429 -1;23654 -1;3\
    2618 -1;32596 -1;37063 -1;38239 -1;38309 -1;38326 -1;38851 -1;28460 -1;34928 -1;38267 -1;3\
    8365 -1;37207 -1;37272 -1;38887 -1;38978 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;4\
    1050 -1;41061 -1;41110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09544 B11520.264;22169 B11520.281;24896 B11520.236;27436 B11520.282;28498 B11520.237;28266 B11\
    520.267;28553 B11520.238;31319 B11520.268;31429 B11520.239;23654 B11520.295;32618 B11520.244;3\
    2596 B11520.284;37063 B11520.245;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B115\
    20.247;28460 B11520.285;34928 B11520.252;38267 B11520.286;38365 B11520.253;37207 B11520.298;37\
    272 B11520.254;38887 B11520.276;38978 B11520.255;33312 B11520.296;39156 B11520.260;39143 B1152\
    0.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1950013) 67108864, degreeTerms% "09541 1;0\
    9543 -1;22152 -1;27421 -1;24919 -1;28514 -1;28278 -1;31333 -1;28583 -1;31453 -1;23654 -1;3\
    2618 -1;32596 -1;37063 -1;38239 -1;38309 -1;38326 -1;38851 -1;28437 -1;38261 -1;34954 -1;3\
    8390 -1;37221 -1;38906 -1;37314 -1;39030 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;4\
    1050 -1;41061 -1;41110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09543 B11520.264;22152 B11520.297;27421 B11520.300;24919 B11520.294;28514 B11520.241;28278 B11\
    520.269;31333 B11520.242;28583 B11520.270;31453 B11520.243;23654 B11520.295;32618 B11520.244;3\
    2596 B11520.284;37063 B11520.245;38239 B11520.271;38309 B11520.246;38326 B11520.272;38851 B115\
    20.247;28437 B11520.291;38261 B11520.301;34954 B11520.292;38390 B11520.257;37221 B11520.304;38\
    906 B11520.302;37314 B11520.278;39030 B11520.259;33312 B11520.296;39156 B11520.260;39143 B1152\
    0.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09541 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1523845) 67108864, degreeTerms% "09541 1;0\
    9542 -1;25626 -1;27513 -1;27551 -1;31641 -1;27298 -1;29118 -1;29132 -1;31761 -1;28460 -1;3\
    4928 -1;38267 -1;38365 -1;37207 -1;37272 -1;38887 -1;38978 -1;28437 -1;38261 -1;34954 -1;3\
    8390 -1;37221 -1;38906 -1;37314 -1;39030 -1;33312 -1;39156 -1;39143 -1;40943 -1;40981 -1;4\
    1050 -1;41061 -1;41110 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09542 B11520.264;25626 B11520.289;27513 B11520.248;27551 B11520.290;31641 B11520.249;27298 B11\
    520.299;29118 B11520.250;29132 B11520.274;31761 B11520.251;28460 B11520.285;34928 B11520.252;3\
    8267 B11520.286;38365 B11520.253;37207 B11520.298;37272 B11520.254;38887 B11520.276;38978 B115\
    20.255;28437 B11520.291;38261 B11520.301;34954 B11520.292;38390 B11520.257;37221 B11520.304;38\
    906 B11520.302;37314 B11520.278;39030 B11520.259;33312 B11520.296;39156 B11520.260;39143 B1152\
    0.288;40943 B11520.261;40981 B11520.279;41050 B11520.262;41061 B11520.280;41110 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-694655) 16777216, degreeTerms% "09548 1;09552 \
    -1;18227 -1;20123 -1;20153 -1;21117 -1;24898 -1;28499 -2;28564 -1;31431 -2;27425 -1;31320 -1;3\
    2590 -1;37064 -1;38310 -1;38852 -1;27539 -1;31647 -1;29129 -1;31766 -1;34937 -1;38375 -2;3728\
    6 -1;38994 -2;38259 -1;38900 -1;39136 -1;40944 -1;41051 -1;41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09552 B11520.231;18227 B11520.232;20123 B11520.233;20153 B11520.234;21117 B11520.235;24898 B11\
    520.236;28499 B11520.237;28564 B11520.238;31431 B11520.239;27425 B11520.300;28499 B11520.241;3\
    1320 B11520.242;31431 B11520.243;32590 B11520.244;37064 B11520.245;38310 B11520.246;38852 B115\
    20.247;27539 B11520.248;31647 B11520.249;29129 B11520.250;31766 B11520.251;34937 B11520.252;38\
    375 B11520.253;37286 B11520.254;38994 B11520.255;38259 B11520.301;38375 B11520.257;38900 B1152\
    0.258;38994 B11520.259;39136 B11520.260;40944 B11520.261;41051 B11520.262;41111 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-694655) 16777216, degreeTerms% "09548 1;09552 \
    -1;18227 -1;20123 -1;20153 -1;21117 -1;27425 -1;28499 -2;31320 -1;31431 -2;24898 -1;28564 -1;3\
    2590 -1;37064 -1;38310 -1;38852 -1;27539 -1;31647 -1;29129 -1;31766 -1;38259 -1;38375 -2;3890\
    0 -1;38994 -2;34937 -1;37286 -1;39136 -1;40944 -1;41051 -1;41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09552 B11520.231;18227 B11520.232;20123 B11520.233;20153 B11520.234;21117 B11520.235;24898 B11\
    520.236;28499 B11520.237;28564 B11520.238;31431 B11520.239;27425 B11520.300;28499 B11520.241;3\
    1320 B11520.242;31431 B11520.243;32590 B11520.244;37064 B11520.245;38310 B11520.246;38852 B115\
    20.247;27539 B11520.248;31647 B11520.249;29129 B11520.250;31766 B11520.251;34937 B11520.252;38\
    375 B11520.253;37286 B11520.254;38994 B11520.255;38259 B11520.301;38375 B11520.257;38900 B1152\
    0.258;38994 B11520.259;39136 B11520.260;40944 B11520.261;41051 B11520.262;41111 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-12051649) 67108864, degreeTerms% "09548 1;\
    09551 -1;18632 -1;20153 -2;21117 -1;28274 -2;28564 -2;31320 -2;31431 -2;38240 -1;38310 -2;\
    38852 -1;27301 -1;29129 -2;31766 -1;37218 -2;37286 -2;38900 -2;38994 -2;40982 -1;41051 -2;\
    41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09551 B11520.264;18632 B11520.265;20153 B11520.234;20153 B11520.266;21117 B11520.235;28274 B11\
    520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;28274 B11520.269;31320 B11520.242;2\
    8564 B11520.270;31431 B11520.243;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B115\
    20.247;27301 B11520.273;29129 B11520.250;29129 B11520.274;31766 B11520.251;37218 B11520.298;37\
    286 B11520.254;38900 B11520.276;38994 B11520.255;37218 B11520.303;38900 B11520.258;37286 B1152\
    0.278;38994 B11520.259;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4944605) 67108864, degreeTerms% "09548 1;09550 \
    -1;22148 -1;24898 -1;27425 -1;28499 -1;28274 -1;28564 -1;31320 -1;31431 -1;23650 -1;32590 -2;3\
    7064 -1;38240 -1;38310 -2;38852 -1;28439 -1;34937 -1;38259 -1;38375 -1;37218 -1;37286 -1;3890\
    0 -1;38994 -1;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09550 B11520.231;22148 B11520.281;24898 B11520.236;27425 B11520.305;28499 B11520.237;28274 B11\
    520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;23650 B11520.283;32590 B11520.244;3\
    2590 B11520.284;37064 B11520.245;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B115\
    20.247;28439 B11520.285;34937 B11520.252;38259 B11520.306;38375 B11520.253;37218 B11520.298;37\
    286 B11520.254;38900 B11520.276;38994 B11520.255;33308 B11520.287;39136 B11520.260;39136 B1152\
    0.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4944605) 67108864, degreeTerms% "09548 1;09550 \
    -1;22148 -1;27425 -1;24898 -1;28499 -1;28274 -1;31320 -1;28564 -1;31431 -1;23650 -1;32590 -2;3\
    7064 -1;38240 -1;38310 -2;38852 -1;28439 -1;38259 -1;34937 -1;38375 -1;37218 -1;38900 -1;3728\
    6 -1;38994 -1;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09550 B11520.231;22148 B11520.281;24898 B11520.236;27425 B11520.305;28499 B11520.237;28274 B11\
    520.267;28564 B11520.238;31320 B11520.268;31431 B11520.239;23650 B11520.283;32590 B11520.244;3\
    2590 B11520.284;37064 B11520.245;38240 B11520.271;38310 B11520.246;38310 B11520.272;38852 B115\
    20.247;28439 B11520.285;34937 B11520.252;38259 B11520.306;38375 B11520.253;37218 B11520.298;37\
    286 B11520.254;38900 B11520.276;38994 B11520.255;33308 B11520.287;39136 B11520.260;39136 B1152\
    0.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09548 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1049697) 33554432, degreeTerms% "09548 1;09549 \
    -1;25640 -1;27539 -2;31647 -1;27301 -1;29129 -2;31766 -1;28439 -2;34937 -2;38259 -2;38375 -2;3\
    7218 -2;37286 -2;38900 -2;38994 -2;33308 -1;39136 -2;40944 -1;40982 -1;41051 -2;41111 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09549 B11520.264;25640 B11520.289;27539 B11520.248;27539 B11520.290;31647 B11520.249;27301 B11\
    520.273;29129 B11520.250;29129 B11520.274;31766 B11520.251;28439 B11520.285;34937 B11520.252;3\
    8259 B11520.306;38375 B11520.253;37218 B11520.298;37286 B11520.254;38900 B11520.276;38994 B115\
    20.255;28439 B11520.291;38259 B11520.301;34937 B11520.292;38375 B11520.257;37218 B11520.303;38\
    900 B11520.258;37286 B11520.278;38994 B11520.259;33308 B11520.287;39136 B11520.260;39136 B1152\
    0.288;40944 B11520.261;40982 B11520.279;41051 B11520.262;41051 B11520.280;41111 B11520.263"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-903459) 33554432, degreeTerms% "09553 1;09559 -\
    1;18228 -1;20124 -1;20154 -1;21118 -1;24901 -1;28501 -1;28565 -1;31432 -1;27426 -1;28506 -1;31\
    326 -1;31439 -1;32620 -1;37066 -1;38311 -1;38853 -1;27537 -1;31644 -1;29128 -1;31763 -1;34938 \
    -1;38376 -1;37287 -1;38995 -1;38264 -1;38369 -1;38893 -1;38985 -1;39160 -1;40945 -1;41052 -1;4\
    1112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09559 B11520.264;18228 B11520.232;20124 B11520.233;20154 B11520.234;21118 B11520.235;24901 B11\
    520.236;28501 B11520.237;28565 B11520.238;31432 B11520.239;27426 B11520.300;28506 B11520.241;3\
    1326 B11520.242;31439 B11520.243;32620 B11520.244;37066 B11520.245;38311 B11520.246;38853 B115\
    20.247;27537 B11520.248;31644 B11520.307;29128 B11520.250;31763 B11520.308;34938 B11520.252;38\
    376 B11520.253;37287 B11520.254;38995 B11520.255;38264 B11520.301;38369 B11520.257;38893 B1152\
    0.258;38985 B11520.259;39160 B11520.260;40945 B11520.261;41052 B11520.262;41112 B11520.263"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1196673) 33554432, degreeTerms% "09553 1;09\
    558 -1;18233 -1;20124 -1;20146 -1;21118 -1;27432 -1;28501 -1;31321 -1;31432 -1;24905 -1;28\
    506 -1;28557 -1;31439 -1;32594 -1;37066 -1;38318 -1;38853 -1;27518 -1;31644 -1;29120 -1;31\
    763 -1;38278 -1;38376 -1;38901 -1;38995 -1;34931 -1;38369 -1;37278 -1;38985 -1;39139 -1;40\
    945 -1;41056 -1;41112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09558 B11520.264;18233 B11520.293;20124 B11520.233;20146 B11520.266;21118 B11520.235;27432 B11\
    520.305;28501 B11520.237;31321 B11520.268;31432 B11520.239;24905 B11520.294;28506 B11520.241;2\
    8557 B11520.270;31439 B11520.243;32594 B11520.284;37066 B11520.245;38318 B11520.272;38853 B115\
    20.247;27518 B11520.290;31644 B11520.307;29120 B11520.274;31763 B11520.308;38278 B11520.286;38\
    376 B11520.253;38901 B11520.276;38995 B11520.255;34931 B11520.292;38369 B11520.257;37278 B1152\
    0.278;38985 B11520.259;39139 B11520.288;40945 B11520.261;41056 B11520.280;41112 B11520.263"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-8397931) 33554432, degreeTerms% "09553 1;09\
    557 -1;18630 -1;20154 -1;20146 -1;21118 -1;28275 -1;28565 -1;31321 -1;31432 -1;28269 -1;31\
    326 -1;28557 -1;31439 -1;38241 -1;38311 -1;38318 -1;38853 -1;27299 -1;29128 -1;29120 -1;31\
    763 -1;37219 -1;37287 -1;38901 -1;38995 -1;37212 -1;38893 -1;37278 -1;38985 -1;40983 -1;41\
    052 -1;41056 -1;41112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09557 B11520.264;18630 B11520.309;20154 B11520.234;20146 B11520.266;21118 B11520.235;28275 B11\
    520.267;28565 B11520.238;31321 B11520.268;31432 B11520.239;28269 B11520.269;31326 B11520.242;2\
    8557 B11520.270;31439 B11520.243;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B115\
    20.247;27299 B11520.310;29128 B11520.250;29120 B11520.274;31763 B11520.308;37219 B11520.298;37\
    287 B11520.254;38901 B11520.276;38995 B11520.255;37212 B11520.303;38893 B11520.258;37278 B1152\
    0.278;38985 B11520.259;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5124347) 67108864, degreeTerms% "09553 1;09\
    556 -1;22170 -1;24901 -1;27432 -1;28501 -1;28275 -1;28565 -1;31321 -1;31432 -1;23653 -1;32\
    620 -1;32594 -1;37066 -1;38241 -1;38311 -1;38318 -1;38853 -1;28465 -1;34938 -1;38278 -1;38\
    376 -1;37219 -1;37287 -1;38901 -1;38995 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;41\
    052 -1;41056 -1;41112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09556 B11520.264;22170 B11520.281;24901 B11520.236;27432 B11520.305;28501 B11520.237;28275 B11\
    520.267;28565 B11520.238;31321 B11520.268;31432 B11520.239;23653 B11520.295;32620 B11520.244;3\
    2594 B11520.284;37066 B11520.245;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B115\
    20.247;28465 B11520.285;34938 B11520.252;38278 B11520.286;38376 B11520.253;37219 B11520.298;37\
    287 B11520.254;38901 B11520.276;38995 B11520.255;33311 B11520.296;39160 B11520.260;39139 B1152\
    0.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-269469) 4194304, degreeTerms% "09553 1;0955\
    5 -1;22151 -1;27426 -1;24905 -1;28506 -1;28269 -1;31326 -1;28557 -1;31439 -1;23653 -1;3262\
    0 -1;32594 -1;37066 -1;38241 -1;38311 -1;38318 -1;38853 -1;28436 -1;38264 -1;34931 -1;3836\
    9 -1;37212 -1;38893 -1;37278 -1;38985 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;4105\
    2 -1;41056 -1;41112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09555 B11520.264;22151 B11520.297;27426 B11520.300;24905 B11520.294;28506 B11520.241;28269 B11\
    520.269;31326 B11520.242;28557 B11520.270;31439 B11520.243;23653 B11520.295;32620 B11520.244;3\
    2594 B11520.284;37066 B11520.245;38241 B11520.271;38311 B11520.246;38318 B11520.272;38853 B115\
    20.247;28436 B11520.291;38264 B11520.301;34931 B11520.292;38369 B11520.257;37212 B11520.303;38\
    893 B11520.258;37278 B11520.278;38985 B11520.259;33311 B11520.296;39160 B11520.260;39139 B1152\
    0.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09553 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15531157) 67108864, degreeTerms% "09553 1;0\
    9554 -1;25627 -1;27537 -1;27518 -1;31644 -1;27299 -1;29128 -1;29120 -1;31763 -1;28465 -1;3\
    4938 -1;38278 -1;38376 -1;37219 -1;37287 -1;38901 -1;38995 -1;28436 -1;38264 -1;34931 -1;3\
    8369 -1;37212 -1;38893 -1;37278 -1;38985 -1;33311 -1;39160 -1;39139 -1;40945 -1;40983 -1;4\
    1052 -1;41056 -1;41112 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09554 B11520.264;25627 B11520.311;27537 B11520.248;27518 B11520.290;31644 B11520.307;27299 B11\
    520.310;29128 B11520.250;29120 B11520.274;31763 B11520.308;28465 B11520.285;34938 B11520.252;3\
    8278 B11520.286;38376 B11520.253;37219 B11520.298;37287 B11520.254;38901 B11520.276;38995 B115\
    20.255;28436 B11520.291;38264 B11520.301;34931 B11520.292;38369 B11520.257;37212 B11520.303;38\
    893 B11520.258;37278 B11520.278;38985 B11520.259;33311 B11520.296;39160 B11520.260;39139 B1152\
    0.288;40945 B11520.261;40983 B11520.279;41052 B11520.262;41056 B11520.280;41112 B11520.263"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-153269) 67108864, degreeTerms% "09560 1;09566 -\
    1;18229 -1;20125 -1;20150 -1;21120 -1;24899 -1;28502 -1;28561 -1;31434 -1;27427 -1;28516 -1;31\
    336 -1;31456 -1;32607 -1;37068 -1;38315 -1;38857 -1;27535 -1;31631 -1;29097 -1;31743 -1;34936 \
    -1;38372 -1;37282 -1;38989 -1;38260 -1;38384 -1;38899 -1;39015 -1;39145 -1;40946 -1;41053 -1;4\
    1113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09566 B11520.264;18229 B11520.232;20125 B11520.233;20150 B11520.234;21120 B11520.235;24899 B11\
    520.236;28502 B11520.237;28561 B11520.238;31434 B11520.239;27427 B11520.300;28516 B11520.241;3\
    1336 B11520.242;31456 B11520.243;32607 B11520.244;37068 B11520.245;38315 B11520.246;38857 B115\
    20.247;27535 B11520.248;31631 B11520.249;29097 B11520.250;31743 B11520.251;34936 B11520.252;38\
    372 B11520.253;37282 B11520.254;38989 B11520.255;38260 B11520.301;38384 B11520.257;38899 B1152\
    0.302;39015 B11520.259;39145 B11520.260;40946 B11520.261;41053 B11520.262;41113 B11520.263"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2693755) 67108864, degreeTerms% "09560 1;09\
    565 -1;18245 -1;20125 -1;20161 -1;21120 -1;27437 -1;28502 -1;31322 -1;31434 -1;24920 -1;28\
    516 -1;28579 -1;31456 -1;32592 -1;37068 -1;38331 -1;38857 -1;27548 -1;31631 -1;29107 -1;31\
    743 -1;38275 -1;38372 -1;38889 -1;38989 -1;34956 -1;38384 -1;37304 -1;39015 -1;39138 -1;40\
    946 -1;41063 -1;41113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09565 B11520.264;18245 B11520.293;20125 B11520.233;20161 B11520.266;21120 B11520.235;27437 B11\
    520.282;28502 B11520.237;31322 B11520.268;31434 B11520.239;24920 B11520.294;28516 B11520.241;2\
    8579 B11520.270;31456 B11520.243;32592 B11520.284;37068 B11520.245;38331 B11520.272;38857 B115\
    20.247;27548 B11520.290;31631 B11520.249;29107 B11520.274;31743 B11520.251;38275 B11520.286;38\
    372 B11520.253;38889 B11520.312;38989 B11520.255;34956 B11520.292;38384 B11520.257;37304 B1152\
    0.278;39015 B11520.259;39138 B11520.288;40946 B11520.261;41063 B11520.280;41113 B11520.263"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-14162311) 67108864, degreeTerms% "09560 1;\
    09564 -1;18617 -1;20150 -1;20161 -1;21120 -1;28261 -1;28561 -1;31322 -1;31434 -1;28274 -1;\
    31336 -1;28579 -1;31456 -1;38243 -1;38315 -1;38331 -1;38857 -1;27294 -1;29097 -1;29107 -1;\
    31743 -1;37210 -1;37282 -1;38889 -1;38989 -1;37218 -1;38899 -1;37304 -1;39015 -1;40984 -1;\
    41053 -1;41063 -1;41113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09564 B11520.264;18617 B11520.265;20150 B11520.234;20161 B11520.266;21120 B11520.235;28261 B11\
    520.313;28561 B11520.238;31322 B11520.268;31434 B11520.239;28274 B11520.314;31336 B11520.242;2\
    8579 B11520.270;31456 B11520.243;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B115\
    20.247;27294 B11520.299;29097 B11520.250;29107 B11520.274;31743 B11520.251;37210 B11520.315;37\
    282 B11520.254;38889 B11520.312;38989 B11520.255;37218 B11520.304;38899 B11520.302;37304 B1152\
    0.278;39015 B11520.259;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-7474441) 67108864, degreeTerms% "09560 1;0\
    9563 -1;22155 -1;24899 -1;27437 -1;28502 -1;28261 -1;28561 -1;31322 -1;31434 -1;23651 -1;3\
    2607 -1;32592 -1;37068 -1;38243 -1;38315 -1;38331 -1;38857 -1;28447 -1;34936 -1;38275 -1;3\
    8372 -1;37210 -1;37282 -1;38889 -1;38989 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;4\
    1053 -1;41063 -1;41113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09563 B11520.264;22155 B11520.281;24899 B11520.236;27437 B11520.282;28502 B11520.237;28261 B11\
    520.313;28561 B11520.238;31322 B11520.268;31434 B11520.239;23651 B11520.295;32607 B11520.244;3\
    2592 B11520.284;37068 B11520.245;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B115\
    20.247;28447 B11520.285;34936 B11520.252;38275 B11520.286;38372 B11520.253;37210 B11520.315;37\
    282 B11520.254;38889 B11520.312;38989 B11520.255;33310 B11520.296;39145 B11520.260;39138 B1152\
    0.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3748977) 67108864, degreeTerms% "09560 1;0\
    9562 -1;22149 -1;27427 -1;24920 -1;28516 -1;28274 -1;31336 -1;28579 -1;31456 -1;23651 -1;3\
    2607 -1;32592 -1;37068 -1;38243 -1;38315 -1;38331 -1;38857 -1;28440 -1;38260 -1;34956 -1;3\
    8384 -1;37218 -1;38899 -1;37304 -1;39015 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;4\
    1053 -1;41063 -1;41113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09562 B11520.264;22149 B11520.297;27427 B11520.300;24920 B11520.294;28516 B11520.241;28274 B11\
    520.314;31336 B11520.242;28579 B11520.270;31456 B11520.243;23651 B11520.295;32607 B11520.244;3\
    2592 B11520.284;37068 B11520.245;38243 B11520.271;38315 B11520.246;38331 B11520.272;38857 B115\
    20.247;28440 B11520.291;38260 B11520.301;34956 B11520.292;38384 B11520.257;37218 B11520.304;38\
    899 B11520.302;37304 B11520.278;39015 B11520.259;33310 B11520.296;39145 B11520.260;39138 B1152\
    0.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09560 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-17134509) 67108864, degreeTerms% "09560 1;\
    09561 -1;25635 -1;27535 -1;27548 -1;31631 -1;27294 -1;29097 -1;29107 -1;31743 -1;28447 -1;\
    34936 -1;38275 -1;38372 -1;37210 -1;37282 -1;38889 -1;38989 -1;28440 -1;38260 -1;34956 -1;\
    38384 -1;37218 -1;38899 -1;37304 -1;39015 -1;33310 -1;39145 -1;39138 -1;40946 -1;40984 -1;\
    41053 -1;41063 -1;41113 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09561 B11520.264;25635 B11520.289;27535 B11520.248;27548 B11520.290;31631 B11520.249;27294 B11\
    520.299;29097 B11520.250;29107 B11520.274;31743 B11520.251;28447 B11520.285;34936 B11520.252;3\
    8275 B11520.286;38372 B11520.253;37210 B11520.315;37282 B11520.254;38889 B11520.312;38989 B115\
    20.255;28440 B11520.291;38260 B11520.301;34956 B11520.292;38384 B11520.257;37218 B11520.304;38\
    899 B11520.302;37304 B11520.278;39015 B11520.259;33310 B11520.296;39145 B11520.260;39138 B1152\
    0.288;40946 B11520.261;40984 B11520.279;41053 B11520.262;41063 B11520.280;41113 B11520.263"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-752097) 33554432, degreeTerms% "09567 1;09\
    573 -1;18230 -1;20126 -1;20151 -1;21121 -1;24902 -1;28503 -1;28563 -1;31435 -1;27423 -1;28\
    515 -1;31334 -1;31455 -1;32616 -1;37070 -1;38316 -1;38858 -1;27536 -1;31633 -1;29105 -1;31\
    746 -1;34939 -1;38373 -1;37283 -1;38990 -1;38258 -1;38380 -1;38892 -1;39009 -1;39155 -1;40\
    947 -1;41054 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09573 B11520.264;18230 B11520.232;20126 B11520.233;20151 B11520.234;21121 B11520.235;24902 B11\
    520.236;28503 B11520.237;28563 B11520.238;31435 B11520.239;27423 B11520.300;28515 B11520.241;3\
    1334 B11520.242;31455 B11520.243;32616 B11520.244;37070 B11520.245;38316 B11520.246;38858 B115\
    20.247;27536 B11520.248;31633 B11520.307;29105 B11520.250;31746 B11520.308;34939 B11520.252;38\
    373 B11520.253;37283 B11520.254;38990 B11520.255;38258 B11520.301;38380 B11520.257;38892 B1152\
    0.302;39009 B11520.259;39155 B11520.260;40947 B11520.261;41054 B11520.262;41114 B11520.263"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11696
end
end

/- ENReplay.Batches.Degree.B0183 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (32275) 67108864, degreeTerms% "09567 1;0957\
    2 -1;18244 -1;20126 -1;20157 -1;21121 -1;27439 -1;28503 -1;31323 -1;31435 -1;24917 -1;2851\
    5 -1;28570 -1;31455 -1;32589 -1;37070 -1;38330 -1;38858 -1;27544 -1;31633 -1;29099 -1;3174\
    6 -1;38276 -1;38373 -1;38896 -1;38990 -1;34949 -1;38380 -1;37299 -1;39009 -1;39135 -1;4094\
    7 -1;41062 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09572 B11712.0;18244 B11712.1;20126 B11712.2;20157 B11712.3;21121 B11712.4;27439 B11712.5;2850\
    3 B11712.6;31323 B11712.7;31435 B11712.8;24917 B11712.9;28515 B11712.10;28570 B11712.11;31455 \
    B11712.12;32589 B11712.13;37070 B11712.14;38330 B11712.15;38858 B11712.16;27544 B11712.17;3163\
    3 B11712.18;29099 B11712.19;31746 B11712.20;38276 B11712.21;38373 B11712.22;38896 B11712.23;38\
    990 B11712.24;34949 B11712.25;38380 B11712.26;37299 B11712.27;39009 B11712.28;39135 B11712.29;\
    40947 B11712.30;41062 B11712.31;41114 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2741157) 33554432, degreeTerms% "09567 1;09\
    571 -1;18619 -1;20151 -1;20157 -1;21121 -1;28273 -1;28563 -1;31323 -1;31435 -1;28262 -1;31\
    334 -1;28570 -1;31455 -1;38244 -1;38316 -1;38330 -1;38858 -1;27295 -1;29105 -1;29099 -1;31\
    746 -1;37216 -1;37283 -1;38896 -1;38990 -1;37213 -1;38892 -1;37299 -1;39009 -1;40985 -1;41\
    054 -1;41062 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09571 B11712.0;18619 B11712.33;20151 B11712.34;20157 B11712.3;21121 B11712.4;28273 B11712\
      .35;28563 B11712.36;31323 B11712.7;31435 B11712.8;28262 B11712.37;31334 B11712.38;28570 \
      B11712.11;31455 B11712.12;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.1\
      6;27295 B11712.41;29105 B11712.42;29099 B11712.19;31746 B11712.20;37216 B11712.43;37283 \
      B11712.44;38896 B11712.23;38990 B11712.24;37213 B11712.45;38892 B11712.46;37299 B11712.2\
      7;39009 B11712.28;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1873659) 67108864, degreeTerms% "09567 1;09\
    570 -1;22167 -1;24902 -1;27439 -1;28503 -1;28273 -1;28563 -1;31323 -1;31435 -1;23649 -1;32\
    616 -1;32589 -1;37070 -1;38244 -1;38316 -1;38330 -1;38858 -1;28473 -1;34939 -1;38276 -1;38\
    373 -1;37216 -1;37283 -1;38896 -1;38990 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41\
    054 -1;41062 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09570 B11712.0;22167 B11712.49;24902 B11712.50;27439 B11712.5;28503 B11712.6;28273 B11712\
      .35;28563 B11712.36;31323 B11712.7;31435 B11712.8;23649 B11712.51;32616 B11712.52;32589 \
      B11712.13;37070 B11712.14;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.1\
      6;28473 B11712.53;34939 B11712.54;38276 B11712.21;38373 B11712.22;37216 B11712.43;37283 \
      B11712.44;38896 B11712.23;38990 B11712.24;33307 B11712.55;39155 B11712.56;39135 B11712.2\
      9;40947 B11712.30;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2520525) 33554432, degreeTerms% "09567 1;09\
    569 -1;22146 -1;27423 -1;24917 -1;28515 -1;28262 -1;31334 -1;28570 -1;31455 -1;23649 -1;32\
    616 -1;32589 -1;37070 -1;38244 -1;38316 -1;38330 -1;38858 -1;28434 -1;38258 -1;34949 -1;38\
    380 -1;37213 -1;38892 -1;37299 -1;39009 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41\
    054 -1;41062 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09569 B11712.0;22146 B11712.57;27423 B11712.58;24917 B11712.9;28515 B11712.10;28262 B11712.37;\
    31334 B11712.38;28570 B11712.11;31455 B11712.12;23649 B11712.51;32616 B11712.52;32589 B11712.1\
    3;37070 B11712.14;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.16;28434 B11712\
    .59;38258 B11712.60;34949 B11712.25;38380 B11712.26;37213 B11712.45;38892 B11712.46;37299 B117\
    12.27;39009 B11712.28;33307 B11712.55;39155 B11712.56;39135 B11712.29;40947 B11712.30;40985 B1\
    1712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6465995) 67108864, degreeTerms% "09567 1;09\
    568 -1;25636 -1;27536 -1;27544 -1;31633 -1;27295 -1;29105 -1;29099 -1;31746 -1;28473 -1;34\
    939 -1;38276 -1;38373 -1;37216 -1;37283 -1;38896 -1;38990 -1;28434 -1;38258 -1;34949 -1;38\
    380 -1;37213 -1;38892 -1;37299 -1;39009 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41\
    054 -1;41062 -1;41114 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09568 B11712.0;25636 B11712.61;27536 B11712.62;27544 B11712.17;31633 B11712.18;27295 B117\
      12.41;29105 B11712.42;29099 B11712.19;31746 B11712.20;28473 B11712.53;34939 B11712.54;38\
      276 B11712.21;38373 B11712.22;37216 B11712.43;37283 B11712.44;38896 B11712.23;38990 B117\
      12.24;28434 B11712.59;38258 B11712.60;34949 B11712.25;38380 B11712.26;37213 B11712.45;38\
      892 B11712.46;37299 B11712.27;39009 B11712.28;33307 B11712.55;39155 B11712.56;39135 B117\
      12.29;40947 B11712.30;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-455307) 67108864, degreeTerms% "09574 1;09580 -\
    1;18231 -1;20127 -1;20142 -1;21122 -1;24903 -1;28505 -1;28552 -1;31437 -1;27428 -1;28523 -1;31\
    338 -1;31458 -1;32636 -1;37079 -1;38317 -1;38859 -1;27510 -1;31639 -1;29116 -1;31760 -1;34927 \
    -1;38364 -1;37271 -1;38977 -1;38283 -1;38393 -1;38905 -1;39031 -1;39174 -1;40948 -1;41055 -1;4\
    1115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09580 B11712.0;18231 B11712.63;20127 B11712.2;20142 B11712.34;21122 B11712.4;24903 B11712\
      .50;28505 B11712.6;28552 B11712.36;31437 B11712.8;27428 B11712.58;28523 B11712.10;31338 \
      B11712.38;31458 B11712.12;32636 B11712.52;37079 B11712.14;38317 B11712.40;38859 B11712.1\
      6;27510 B11712.62;31639 B11712.64;29116 B11712.42;31760 B11712.65;34927 B11712.54;38364 \
      B11712.22;37271 B11712.44;38977 B11712.24;38283 B11712.60;38393 B11712.26;38905 B11712.4\
      6;39031 B11712.28;39174 B11712.56;40948 B11712.30;41055 B11712.48;41115 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (240099) 16777216, degreeTerms% "09574 1;0957\
    9 -1;18246 -1;20127 -1;20165 -1;21122 -1;27440 -1;28505 -1;31325 -1;31437 -1;24928 -1;2852\
    3 -1;28585 -1;31458 -1;32641 -1;37079 -1;38332 -1;38859 -1;27549 -1;31639 -1;29131 -1;3176\
    0 -1;38266 -1;38364 -1;38886 -1;38977 -1;34957 -1;38393 -1;37315 -1;39031 -1;39188 -1;4094\
    8 -1;41064 -1;41115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09579 B11712.0;18246 B11712.1;20127 B11712.2;20165 B11712.3;21122 B11712.4;27440 B11712.5;2850\
    5 B11712.6;31325 B11712.7;31437 B11712.8;24928 B11712.9;28523 B11712.10;28585 B11712.11;31458 \
    B11712.12;32641 B11712.13;37079 B11712.14;38332 B11712.15;38859 B11712.16;27549 B11712.17;3163\
    9 B11712.64;29131 B11712.19;31760 B11712.65;38266 B11712.21;38364 B11712.22;38886 B11712.23;38\
    977 B11712.24;34957 B11712.25;38393 B11712.26;37315 B11712.27;39031 B11712.28;39188 B11712.29;\
    40948 B11712.30;41064 B11712.31;41115 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (165015) 33554432, degreeTerms% "09574 1;0957\
    8 -1;18627 -1;20142 -1;20165 -1;21122 -1;28265 -1;28552 -1;31325 -1;31437 -1;28279 -1;3133\
    8 -1;28585 -1;31458 -1;38245 -1;38317 -1;38332 -1;38859 -1;27296 -1;29116 -1;29131 -1;3176\
    0 -1;37205 -1;37271 -1;38886 -1;38977 -1;37220 -1;38905 -1;37315 -1;39031 -1;40986 -1;4105\
    5 -1;41064 -1;41115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09578 B11712.0;18627 B11712.66;20142 B11712.34;20165 B11712.3;21122 B11712.4;28265 B11712\
      .35;28552 B11712.36;31325 B11712.7;31437 B11712.8;28279 B11712.67;31338 B11712.38;28585 \
      B11712.11;31458 B11712.12;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.1\
      6;27296 B11712.68;29116 B11712.42;29131 B11712.19;31760 B11712.65;37205 B11712.43;37271 \
      B11712.44;38886 B11712.23;38977 B11712.24;37220 B11712.45;38905 B11712.46;37315 B11712.2\
      7;39031 B11712.28;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2142531) 67108864, degreeTerms% "09574 1;09\
    577 -1;22178 -1;24903 -1;27440 -1;28505 -1;28265 -1;28552 -1;31325 -1;31437 -1;23664 -1;32\
    636 -1;32641 -1;37079 -1;38245 -1;38317 -1;38332 -1;38859 -1;28457 -1;34927 -1;38266 -1;38\
    364 -1;37205 -1;37271 -1;38886 -1;38977 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41\
    055 -1;41064 -1;41115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09577 B11712.0;22178 B11712.49;24903 B11712.50;27440 B11712.5;28505 B11712.6;28265 B11712\
      .35;28552 B11712.36;31325 B11712.7;31437 B11712.8;23664 B11712.69;32636 B11712.52;32641 \
      B11712.13;37079 B11712.14;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.1\
      6;28457 B11712.53;34927 B11712.54;38266 B11712.21;38364 B11712.22;37205 B11712.43;37271 \
      B11712.44;38886 B11712.23;38977 B11712.24;33329 B11712.70;39174 B11712.56;39188 B11712.2\
      9;40948 B11712.30;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-251851) 67108864, degreeTerms% "09574 1;09576 -\
    1;22180 -1;27428 -1;24928 -1;28523 -1;28279 -1;31338 -1;28585 -1;31458 -1;23664 -1;32636 -1;32\
    641 -1;37079 -1;38245 -1;38317 -1;38332 -1;38859 -1;28463 -1;38283 -1;34957 -1;38393 -1;37220 \
    -1;38905 -1;37315 -1;39031 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41055 -1;41064 -1;4\
    1115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09576 B11712.0;22180 B11712.57;27428 B11712.58;24928 B11712.9;28523 B11712.10;28279 B11712.67;\
    31338 B11712.38;28585 B11712.11;31458 B11712.12;23664 B11712.69;32636 B11712.52;32641 B11712.1\
    3;37079 B11712.14;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.16;28463 B11712\
    .59;38283 B11712.60;34957 B11712.25;38393 B11712.26;37220 B11712.45;38905 B11712.46;37315 B117\
    12.27;39031 B11712.28;33329 B11712.70;39174 B11712.56;39188 B11712.29;40948 B11712.30;40986 B1\
    1712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-202007) 67108864, degreeTerms% "09574 1;09\
    575 -1;25620 -1;27510 -1;27549 -1;31639 -1;27296 -1;29116 -1;29131 -1;31760 -1;28457 -1;34\
    927 -1;38266 -1;38364 -1;37205 -1;37271 -1;38886 -1;38977 -1;28463 -1;38283 -1;34957 -1;38\
    393 -1;37220 -1;38905 -1;37315 -1;39031 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41\
    055 -1;41064 -1;41115 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09575 B11712.0;25620 B11712.71;27510 B11712.62;27549 B11712.17;31639 B11712.64;27296 B117\
      12.68;29116 B11712.42;29131 B11712.19;31760 B11712.65;28457 B11712.53;34927 B11712.54;38\
      266 B11712.21;38364 B11712.22;37205 B11712.43;37271 B11712.44;38886 B11712.23;38977 B117\
      12.24;28463 B11712.59;38283 B11712.60;34957 B11712.25;38393 B11712.26;37220 B11712.45;38\
      905 B11712.46;37315 B11712.27;39031 B11712.28;33329 B11712.70;39174 B11712.56;39188 B117\
      12.29;40948 B11712.30;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2414003) 67108864, degreeTerms% "09581 1;0\
    9585 -1;18234 -1;20129 -1;20147 -1;21123 -1;24908 -1;28508 -2;28558 -1;31440 -2;27433 -1;3\
    1327 -1;32638 -1;37080 -1;38319 -1;38860 -1;27516 -1;31642 -1;29119 -1;31762 -1;34932 -1;3\
    8370 -2;37279 -1;38986 -2;38271 -1;38894 -1;39178 -1;40949 -1;41057 -1;41116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09585 B11712.72;18234 B11712.63;20129 B11712.2;20147 B11712.34;21123 B11712.4;24908 B11712.50;\
    28508 B11712.6;28558 B11712.36;31440 B11712.8;27433 B11712.58;28508 B11712.10;31327 B11712.38;\
    31440 B11712.12;32638 B11712.52;37080 B11712.14;38319 B11712.40;38860 B11712.16;27516 B11712.6\
    2;31642 B11712.64;29119 B11712.42;31762 B11712.65;34932 B11712.54;38370 B11712.22;37279 B11712\
    .44;38986 B11712.24;38271 B11712.73;38370 B11712.26;38894 B11712.74;38986 B11712.28;39178 B117\
    12.56;40949 B11712.30;41057 B11712.48;41116 B11712.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2414003) 67108864, degreeTerms% "09581 1;0\
    9585 -1;18234 -1;20129 -1;20147 -1;21123 -1;27433 -1;28508 -2;31327 -1;31440 -2;24908 -1;2\
    8558 -1;32638 -1;37080 -1;38319 -1;38860 -1;27516 -1;31642 -1;29119 -1;31762 -1;38271 -1;3\
    8370 -2;38894 -1;38986 -2;34932 -1;37279 -1;39178 -1;40949 -1;41057 -1;41116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09585 B11712.72;18234 B11712.63;20129 B11712.2;20147 B11712.34;21123 B11712.4;24908 B11712.50;\
    28508 B11712.6;28558 B11712.36;31440 B11712.8;27433 B11712.58;28508 B11712.10;31327 B11712.38;\
    31440 B11712.12;32638 B11712.52;37080 B11712.14;38319 B11712.40;38860 B11712.16;27516 B11712.6\
    2;31642 B11712.64;29119 B11712.42;31762 B11712.65;34932 B11712.54;38370 B11712.22;37279 B11712\
    .44;38986 B11712.24;38271 B11712.73;38370 B11712.26;38894 B11712.74;38986 B11712.28;39178 B117\
    12.56;40949 B11712.30;41057 B11712.48;41116 B11712.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-6473401) 67108864, degreeTerms% "09581 1;0\
    9584 -1;18629 -1;20147 -2;21123 -1;28270 -2;28558 -2;31327 -2;31440 -2;38246 -1;38319 -2;3\
    8860 -1;27297 -1;29119 -2;31762 -1;37214 -2;37279 -2;38894 -2;38986 -2;40987 -1;41057 -2;4\
    1116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09584 B11712.0;18629 B11712.66;20147 B11712.34;20147 B11712.3;21123 B11712.4;28270 B11712\
      .35;28558 B11712.36;31327 B11712.7;31440 B11712.8;28270 B11712.67;31327 B11712.38;28558 \
      B11712.11;31440 B11712.12;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712.1\
      6;27297 B11712.75;29119 B11712.42;29119 B11712.19;31762 B11712.65;37214 B11712.43;37279 \
      B11712.44;38894 B11712.23;38986 B11712.24;37214 B11712.76;38894 B11712.74;37279 B11712.2\
      7;38986 B11712.28;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2059811) 33554432, degreeTerms% "09581 1;0\
    9583 -1;22179 -1;24908 -1;27433 -1;28508 -1;28270 -1;28558 -1;31327 -1;31440 -1;23665 -1;3\
    2638 -2;37080 -1;38246 -1;38319 -2;38860 -1;28458 -1;34932 -1;38271 -1;38370 -1;37214 -1;3\
    7279 -1;38894 -1;38986 -1;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09583 B11712.72;22179 B11712.49;24908 B11712.50;27433 B11712.77;28508 B11712.6;28270 B117\
      12.35;28558 B11712.36;31327 B11712.7;31440 B11712.8;23665 B11712.69;32638 B11712.52;3263\
      8 B11712.13;37080 B11712.14;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712\
      .16;28458 B11712.53;34932 B11712.54;38271 B11712.21;38370 B11712.22;37214 B11712.43;3727\
      9 B11712.44;38894 B11712.23;38986 B11712.24;33330 B11712.70;39178 B11712.56;39178 B11712\
      .29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2059811) 33554432, degreeTerms% "09581 1;0\
    9583 -1;22179 -1;27433 -1;24908 -1;28508 -1;28270 -1;31327 -1;28558 -1;31440 -1;23665 -1;3\
    2638 -2;37080 -1;38246 -1;38319 -2;38860 -1;28458 -1;38271 -1;34932 -1;38370 -1;37214 -1;3\
    8894 -1;37279 -1;38986 -1;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09583 B11712.72;22179 B11712.49;24908 B11712.50;27433 B11712.77;28508 B11712.6;28270 B117\
      12.35;28558 B11712.36;31327 B11712.7;31440 B11712.8;23665 B11712.69;32638 B11712.52;3263\
      8 B11712.13;37080 B11712.14;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712\
      .16;28458 B11712.53;34932 B11712.54;38271 B11712.21;38370 B11712.22;37214 B11712.43;3727\
      9 B11712.44;38894 B11712.23;38986 B11712.24;33330 B11712.70;39178 B11712.56;39178 B11712\
      .29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9917655) 67108864, degreeTerms% "09581 1;09582 \
    -1;25621 -1;27516 -2;31642 -1;27297 -1;29119 -2;31762 -1;28458 -2;34932 -2;38271 -2;38370 -2;3\
    7214 -2;37279 -2;38894 -2;38986 -2;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09582 B11712.0;25621 B11712.71;27516 B11712.62;27516 B11712.17;31642 B11712.64;27297 B117\
      12.75;29119 B11712.42;29119 B11712.19;31762 B11712.65;28458 B11712.53;34932 B11712.54;38\
      271 B11712.21;38370 B11712.22;37214 B11712.43;37279 B11712.44;38894 B11712.23;38986 B117\
      12.24;28458 B11712.59;38271 B11712.73;34932 B11712.25;38370 B11712.26;37214 B11712.76;38\
      894 B11712.74;37279 B11712.27;38986 B11712.28;33330 B11712.70;39178 B11712.56;39178 B117\
      12.29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-7802781) 67108864, degreeTerms% "09586 1;09\
    592 -1;18235 -1;20131 -1;20144 -1;21125 -1;24906 -1;28509 -1;28554 -1;31442 -1;27434 -1;28\
    525 -1;31340 -1;31461 -1;32611 -1;37082 -1;38323 -1;38864 -1;27514 -1;31630 -1;29095 -1;31\
    742 -1;34930 -1;38366 -1;37274 -1;38980 -1;38281 -1;38385 -1;38898 -1;39016 -1;39148 -1;40\
    950 -1;41058 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09592 B11712.0;18235 B11712.63;20131 B11712.2;20144 B11712.34;21125 B11712.4;24906 B11712\
      .50;28509 B11712.6;28554 B11712.36;31442 B11712.8;27434 B11712.58;28525 B11712.10;31340 \
      B11712.38;31461 B11712.12;32611 B11712.52;37082 B11712.14;38323 B11712.40;38864 B11712.1\
      6;27514 B11712.62;31630 B11712.64;29095 B11712.42;31742 B11712.65;34930 B11712.54;38366 \
      B11712.22;37274 B11712.44;38980 B11712.24;38281 B11712.60;38385 B11712.26;38898 B11712.4\
      6;39016 B11712.28;39148 B11712.56;40950 B11712.30;41058 B11712.48;41117 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4589369) 33554432, degreeTerms% "09586 1;09\
    591 -1;18248 -1;20131 -1;20162 -1;21125 -1;27438 -1;28509 -1;31328 -1;31442 -1;24929 -1;28\
    525 -1;28580 -1;31461 -1;32631 -1;37082 -1;38337 -1;38864 -1;27546 -1;31630 -1;29106 -1;31\
    742 -1;38268 -1;38366 -1;38888 -1;38980 -1;34959 -1;38385 -1;37305 -1;39016 -1;39173 -1;40\
    950 -1;41066 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09591 B11712.0;18248 B11712.1;20131 B11712.2;20162 B11712.3;21125 B11712.4;27438 B11712.77;285\
    09 B11712.6;31328 B11712.7;31442 B11712.8;24929 B11712.9;28525 B11712.10;28580 B11712.11;3146\
    1 B11712.12;32631 B11712.13;37082 B11712.14;38337 B11712.15;38864 B11712.16;27546 B11712.17;31\
    630 B11712.64;29106 B11712.19;31742 B11712.65;38268 B11712.21;38366 B11712.22;38888 B11712.23;\
    38980 B11712.24;34959 B11712.25;38385 B11712.26;37305 B11712.27;39016 B11712.28;39173 B11712.2\
    9;40950 B11712.30;41066 B11712.31;41117 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-9354385) 33554432, degreeTerms% "09586 1;09\
    590 -1;18616 -1;20144 -1;20162 -1;21125 -1;28260 -1;28554 -1;31328 -1;31442 -1;28276 -1;31\
    340 -1;28580 -1;31461 -1;38248 -1;38323 -1;38337 -1;38864 -1;27292 -1;29095 -1;29106 -1;31\
    742 -1;37208 -1;37274 -1;38888 -1;38980 -1;37217 -1;38898 -1;37305 -1;39016 -1;40988 -1;41\
    058 -1;41066 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09590 B11712.0;18616 B11712.66;20144 B11712.34;20162 B11712.3;21125 B11712.4;28260 B11712\
      .78;28554 B11712.36;31328 B11712.7;31442 B11712.8;28276 B11712.37;31340 B11712.38;28580 \
      B11712.11;31461 B11712.12;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.1\
      6;27292 B11712.68;29095 B11712.42;29106 B11712.19;31742 B11712.65;37208 B11712.43;37274 \
      B11712.44;38888 B11712.23;38980 B11712.24;37217 B11712.45;38898 B11712.46;37305 B11712.2\
      7;39016 B11712.28;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-6427389) 67108864, degreeTerms% "09586 1;09\
    589 -1;22158 -1;24906 -1;27438 -1;28509 -1;28260 -1;28554 -1;31328 -1;31442 -1;23660 -1;32\
    611 -1;32631 -1;37082 -1;38248 -1;38323 -1;38337 -1;38864 -1;28444 -1;34930 -1;38268 -1;38\
    366 -1;37208 -1;37274 -1;38888 -1;38980 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;41\
    058 -1;41066 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09589 B11712.0;22158 B11712.49;24906 B11712.50;27438 B11712.77;28509 B11712.6;28260 B11712.78;\
    28554 B11712.36;31328 B11712.7;31442 B11712.8;23660 B11712.69;32611 B11712.52;32631 B11712.13;\
    37082 B11712.14;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.16;28444 B11712.5\
    3;34930 B11712.54;38268 B11712.21;38366 B11712.22;37208 B11712.43;37274 B11712.44;38888 B11712\
    .23;38980 B11712.24;33325 B11712.70;39148 B11712.56;39173 B11712.29;40950 B11712.30;40988 B117\
    12.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2913975) 16777216, degreeTerms% "09586 1;09\
    588 -1;22174 -1;27434 -1;24929 -1;28525 -1;28276 -1;31340 -1;28580 -1;31461 -1;23660 -1;32\
    611 -1;32631 -1;37082 -1;38248 -1;38323 -1;38337 -1;38864 -1;28466 -1;38281 -1;34959 -1;38\
    385 -1;37217 -1;38898 -1;37305 -1;39016 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;41\
    058 -1;41066 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09588 B11712.0;22174 B11712.57;27434 B11712.58;24929 B11712.9;28525 B11712.10;28276 B11712.37;\
    31340 B11712.38;28580 B11712.11;31461 B11712.12;23660 B11712.69;32611 B11712.52;32631 B11712.1\
    3;37082 B11712.14;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.16;28466 B11712\
    .59;38281 B11712.60;34959 B11712.25;38385 B11712.26;37217 B11712.45;38898 B11712.46;37305 B117\
    12.27;39016 B11712.28;33325 B11712.70;39148 B11712.56;39173 B11712.29;40950 B11712.30;40988 B1\
    1712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-12994671) 67108864, degreeTerms% "09586 1;0\
    9587 -1;25623 -1;27514 -1;27546 -1;31630 -1;27292 -1;29095 -1;29106 -1;31742 -1;28444 -1;3\
    4930 -1;38268 -1;38366 -1;37208 -1;37274 -1;38888 -1;38980 -1;28466 -1;38281 -1;34959 -1;3\
    8385 -1;37217 -1;38898 -1;37305 -1;39016 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;4\
    1058 -1;41066 -1;41117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09587 B11712.0;25623 B11712.71;27514 B11712.62;27546 B11712.17;31630 B11712.64;27292 B117\
      12.68;29095 B11712.42;29106 B11712.19;31742 B11712.65;28444 B11712.53;34930 B11712.54;38\
      268 B11712.21;38366 B11712.22;37208 B11712.43;37274 B11712.44;38888 B11712.23;38980 B117\
      12.24;28466 B11712.59;38281 B11712.60;34959 B11712.25;38385 B11712.26;37217 B11712.45;38\
      898 B11712.46;37305 B11712.27;39016 B11712.28;33325 B11712.70;39148 B11712.56;39173 B117\
      12.29;40950 B11712.30;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (711251) 67108864, degreeTerms% "09593 1;0959\
    9 -1;18236 -1;20132 -1;20145 -1;21126 -1;24909 -1;28510 -1;28556 -1;31443 -1;27430 -1;2852\
    4 -1;31339 -1;31460 -1;32629 -1;37084 -1;38324 -1;38865 -1;27515 -1;31632 -1;29103 -1;3174\
    5 -1;34933 -1;38367 -1;37275 -1;38981 -1;38277 -1;38381 -1;38891 -1;39010 -1;39169 -1;4095\
    1 -1;41059 -1;41118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09599 B11712.0;18236 B11712.63;20132 B11712.2;20145 B11712.34;21126 B11712.4;24909 B11712\
      .50;28510 B11712.6;28556 B11712.36;31443 B11712.8;27430 B11712.58;28524 B11712.10;31339 \
      B11712.38;31460 B11712.12;32629 B11712.52;37084 B11712.14;38324 B11712.40;38865 B11712.1\
      6;27515 B11712.62;31632 B11712.18;29103 B11712.42;31745 B11712.20;34933 B11712.54;38367 \
      B11712.22;37275 B11712.44;38981 B11712.24;38277 B11712.60;38381 B11712.26;38891 B11712.4\
      6;39010 B11712.28;39169 B11712.56;40951 B11712.30;41059 B11712.48;41118 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2161471) 67108864, degreeTerms% "09593 1;09\
    598 -1;18247 -1;20132 -1;20158 -1;21126 -1;27442 -1;28510 -1;31329 -1;31443 -1;24923 -1;28\
    524 -1;28571 -1;31460 -1;32613 -1;37084 -1;38336 -1;38865 -1;27542 -1;31632 -1;29098 -1;31\
    745 -1;38269 -1;38367 -1;38889 -1;38981 -1;34950 -1;38381 -1;37300 -1;39010 -1;39152 -1;40\
    951 -1;41065 -1;41118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09598 B11712.0;18247 B11712.1;20132 B11712.2;20158 B11712.3;21126 B11712.4;27442 B11712.5;2851\
    0 B11712.6;31329 B11712.7;31443 B11712.8;24923 B11712.9;28524 B11712.10;28571 B11712.11;31460 \
    B11712.12;32613 B11712.13;37084 B11712.14;38336 B11712.15;38865 B11712.16;27542 B11712.17;3163\
    2 B11712.18;29098 B11712.19;31745 B11712.20;38269 B11712.21;38367 B11712.22;38889 B11712.23;38\
    981 B11712.24;34950 B11712.25;38381 B11712.26;37300 B11712.27;39010 B11712.28;39152 B11712.29;\
    40951 B11712.30;41065 B11712.31;41118 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2526005) 67108864, degreeTerms% "09593 1;09\
    597 -1;18618 -1;20145 -1;20158 -1;21126 -1;28268 -1;28556 -1;31329 -1;31443 -1;28264 -1;31\
    339 -1;28571 -1;31460 -1;38249 -1;38324 -1;38336 -1;38865 -1;27293 -1;29103 -1;29098 -1;31\
    745 -1;37210 -1;37275 -1;38889 -1;38981 -1;37211 -1;38891 -1;37300 -1;39010 -1;40989 -1;41\
    059 -1;41065 -1;41118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09597 B11712.0;18618 B11712.33;20145 B11712.34;20158 B11712.3;21126 B11712.4;28268 B11712\
      .35;28556 B11712.36;31329 B11712.7;31443 B11712.8;28264 B11712.37;31339 B11712.38;28571 \
      B11712.11;31460 B11712.12;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.1\
      6;27293 B11712.41;29103 B11712.42;29098 B11712.19;31745 B11712.20;37210 B11712.43;37275 \
      B11712.44;38889 B11712.23;38981 B11712.24;37211 B11712.45;38891 B11712.46;37300 B11712.2\
      7;39010 B11712.28;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2755537) 67108864, degreeTerms% "09593 1;0\
    9596 -1;22173 -1;24909 -1;27442 -1;28510 -1;28268 -1;28556 -1;31329 -1;31443 -1;23661 -1;3\
    2629 -1;32613 -1;37084 -1;38249 -1;38324 -1;38336 -1;38865 -1;28461 -1;34933 -1;38269 -1;3\
    8367 -1;37210 -1;37275 -1;38889 -1;38981 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;4\
    1059 -1;41065 -1;41118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09596 B11712.0;22173 B11712.49;24909 B11712.50;27442 B11712.5;28510 B11712.6;28268 B11712\
      .35;28556 B11712.36;31329 B11712.7;31443 B11712.8;23661 B11712.51;32629 B11712.52;32613 \
      B11712.13;37084 B11712.14;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.1\
      6;28461 B11712.53;34933 B11712.54;38269 B11712.21;38367 B11712.22;37210 B11712.43;37275 \
      B11712.44;38889 B11712.23;38981 B11712.24;33326 B11712.55;39169 B11712.56;39152 B11712.2\
      9;40951 B11712.30;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (427747) 67108864, degreeTerms% "09593 1;09595 -\
    1;22159 -1;27430 -1;24923 -1;28524 -1;28264 -1;31339 -1;28571 -1;31460 -1;23661 -1;32629 -1;32\
    613 -1;37084 -1;38249 -1;38324 -1;38336 -1;38865 -1;28445 -1;38277 -1;34950 -1;38381 -1;37211 \
    -1;38891 -1;37300 -1;39010 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;41059 -1;41065 -1;4\
    1118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09595 B11712.0;22159 B11712.57;27430 B11712.58;24923 B11712.9;28524 B11712.10;28264 B11712.37;\
    31339 B11712.38;28571 B11712.11;31460 B11712.12;23661 B11712.51;32629 B11712.52;32613 B11712.1\
    3;37084 B11712.14;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.16;28445 B11712\
    .59;38277 B11712.60;34950 B11712.25;38381 B11712.26;37211 B11712.45;38891 B11712.46;37300 B117\
    12.27;39010 B11712.28;33326 B11712.55;39169 B11712.56;39152 B11712.29;40951 B11712.30;40989 B1\
    1712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2872063) 67108864, degreeTerms% "09593 1;0\
    9594 -1;25624 -1;27515 -1;27542 -1;31632 -1;27293 -1;29103 -1;29098 -1;31745 -1;28461 -1;3\
    4933 -1;38269 -1;38367 -1;37210 -1;37275 -1;38889 -1;38981 -1;28445 -1;38277 -1;34950 -1;3\
    8381 -1;37211 -1;38891 -1;37300 -1;39010 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;4\
    1059 -1;41065 -1;41118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09594 B11712.0;25624 B11712.71;27515 B11712.62;27542 B11712.17;31632 B11712.18;27293 B117\
      12.41;29103 B11712.42;29098 B11712.19;31745 B11712.20;28461 B11712.53;34933 B11712.54;38\
      269 B11712.21;38367 B11712.22;37210 B11712.43;37275 B11712.44;38889 B11712.23;38981 B117\
      12.24;28445 B11712.59;38277 B11712.60;34950 B11712.25;38381 B11712.26;37211 B11712.45;38\
      891 B11712.46;37300 B11712.27;39010 B11712.28;33326 B11712.55;39169 B11712.56;39152 B117\
      12.29;40951 B11712.30;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (316119) 33554432, degreeTerms% "09600 1;09606 -\
    1;18249 -1;20133 -1;20155 -1;21129 -1;24921 -1;28527 -1;28567 -1;31467 -1;27443 -1;28530 -1;31\
    346 -1;31470 -1;32606 -1;37089 -1;38350 -1;38873 -1;27540 -1;31627 -1;29092 -1;31738 -1;34948 \
    -1;38377 -1;37295 -1;39004 -1;38280 -1;38382 -1;38895 -1;39011 -1;39144 -1;40952 -1;41067 -1;4\
    1119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09606 B11712.0;18249 B11712.63;20133 B11712.2;20155 B11712.34;21129 B11712.4;24921 B11712\
      .50;28527 B11712.6;28567 B11712.36;31467 B11712.8;27443 B11712.79;28530 B11712.10;31346 \
      B11712.38;31470 B11712.12;32606 B11712.52;37089 B11712.14;38350 B11712.40;38873 B11712.1\
      6;27540 B11712.62;31627 B11712.64;29092 B11712.42;31738 B11712.65;34948 B11712.54;38377 \
      B11712.22;37295 B11712.44;39004 B11712.24;38280 B11712.73;38382 B11712.26;38895 B11712.4\
      6;39011 B11712.28;39144 B11712.56;40952 B11712.30;41067 B11712.48;41119 B11712.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (4467871) 67108864, degreeTerms% "09600 1;09\
    605 -1;18251 -1;20133 -1;20159 -1;21129 -1;27435 -1;28527 -1;31342 -1;31467 -1;24930 -1;28\
    530 -1;28578 -1;31470 -1;32627 -1;37089 -1;38352 -1;38873 -1;27545 -1;31627 -1;29101 -1;31\
    738 -1;38274 -1;38377 -1;38886 -1;39004 -1;34960 -1;38382 -1;37301 -1;39011 -1;39168 -1;40\
    952 -1;41069 -1;41119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09605 B11712.0;18251 B11712.1;20133 B11712.2;20159 B11712.3;21129 B11712.4;27435 B11712.77;285\
    27 B11712.6;31342 B11712.7;31467 B11712.8;24930 B11712.9;28530 B11712.10;28578 B11712.11;3147\
    0 B11712.12;32627 B11712.13;37089 B11712.14;38352 B11712.15;38873 B11712.16;27545 B11712.17;31\
    627 B11712.64;29101 B11712.19;31738 B11712.65;38274 B11712.80;38377 B11712.22;38886 B11712.81;\
    39004 B11712.24;34960 B11712.25;38382 B11712.26;37301 B11712.27;39011 B11712.28;39168 B11712.2\
    9;40952 B11712.30;41069 B11712.31;41119 B11712.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2913595) 67108864, degreeTerms% "09600 1;0\
    9604 -1;18612 -1;20155 -1;20159 -1;21129 -1;28256 -1;28567 -1;31342 -1;31467 -1;28272 -1;3\
    1346 -1;28578 -1;31470 -1;38252 -1;38350 -1;38352 -1;38873 -1;27290 -1;29092 -1;29101 -1;3\
    1738 -1;37205 -1;37295 -1;38886 -1;39004 -1;37215 -1;38895 -1;37301 -1;39011 -1;40990 -1;4\
    1067 -1;41069 -1;41119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09604 B11712.0;18612 B11712.66;20155 B11712.34;20159 B11712.3;21129 B11712.4;28256 B11712\
      .78;28567 B11712.36;31342 B11712.7;31467 B11712.8;28272 B11712.37;31346 B11712.38;28578 \
      B11712.11;31470 B11712.12;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.1\
      6;27290 B11712.68;29092 B11712.42;29101 B11712.19;31738 B11712.65;37205 B11712.82;37295 \
      B11712.44;38886 B11712.81;39004 B11712.24;37215 B11712.45;38895 B11712.46;37301 B11712.2\
      7;39011 B11712.28;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (750409) 16777216, degreeTerms% "09600 1;0960\
    3 -1;22153 -1;24921 -1;27435 -1;28527 -1;28256 -1;28567 -1;31342 -1;31467 -1;23655 -1;3260\
    6 -1;32627 -1;37089 -1;38252 -1;38350 -1;38352 -1;38873 -1;28442 -1;34948 -1;38274 -1;3837\
    7 -1;37205 -1;37295 -1;38886 -1;39004 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;4106\
    7 -1;41069 -1;41119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09603 B11712.0;22153 B11712.49;24921 B11712.50;27435 B11712.77;28527 B11712.6;28256 B11712.78;\
    28567 B11712.36;31342 B11712.7;31467 B11712.8;23655 B11712.69;32606 B11712.52;32627 B11712.13;\
    37089 B11712.14;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.16;28442 B11712.5\
    3;34948 B11712.54;38274 B11712.80;38377 B11712.22;37205 B11712.82;37295 B11712.44;38886 B11712\
    .81;39004 B11712.24;33323 B11712.70;39144 B11712.56;39168 B11712.29;40952 B11712.30;40990 B117\
    12.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1679837) 67108864, degreeTerms% "09600 1;09\
    602 -1;22171 -1;27443 -1;24930 -1;28530 -1;28272 -1;31346 -1;28578 -1;31470 -1;23655 -1;32\
    606 -1;32627 -1;37089 -1;38252 -1;38350 -1;38352 -1;38873 -1;28475 -1;38280 -1;34960 -1;38\
    382 -1;37215 -1;38895 -1;37301 -1;39011 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;41\
    067 -1;41069 -1;41119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09602 B11712.0;22171 B11712.57;27443 B11712.79;24930 B11712.9;28530 B11712.10;28272 B11712.37;\
    31346 B11712.38;28578 B11712.11;31470 B11712.12;23655 B11712.69;32606 B11712.52;32627 B11712.1\
    3;37089 B11712.14;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.16;28475 B11712\
    .59;38280 B11712.73;34960 B11712.25;38382 B11712.26;37215 B11712.45;38895 B11712.46;37301 B117\
    12.27;39011 B11712.28;33323 B11712.70;39144 B11712.56;39168 B11712.29;40952 B11712.30;40990 B1\
    1712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3485209) 33554432, degreeTerms% "09600 1;09\
    601 -1;25632 -1;27540 -1;27545 -1;31627 -1;27290 -1;29092 -1;29101 -1;31738 -1;28442 -1;34\
    948 -1;38274 -1;38377 -1;37205 -1;37295 -1;38886 -1;39004 -1;28475 -1;38280 -1;34960 -1;38\
    382 -1;37215 -1;38895 -1;37301 -1;39011 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;41\
    067 -1;41069 -1;41119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09601 B11712.0;25632 B11712.71;27540 B11712.62;27545 B11712.17;31627 B11712.64;27290 B117\
      12.68;29092 B11712.42;29101 B11712.19;31738 B11712.65;28442 B11712.53;34948 B11712.54;38\
      274 B11712.80;38377 B11712.22;37205 B11712.82;37295 B11712.44;38886 B11712.81;39004 B117\
      12.24;28475 B11712.59;38280 B11712.73;34960 B11712.25;38382 B11712.26;37215 B11712.45;38\
      895 B11712.46;37301 B11712.27;39011 B11712.28;33323 B11712.70;39144 B11712.56;39168 B117\
      12.29;40952 B11712.30;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2799009) 67108864, degreeTerms% "09607 1;09611 \
    -1;18250 -1;20134 -1;20156 -1;21130 -1;24924 -1;28528 -2;28569 -1;31468 -2;27439 -1;31344 -1;3\
    2609 -1;37090 -1;38351 -1;38874 -1;27541 -1;31628 -1;29093 -1;31739 -1;34951 -1;38378 -2;3729\
    6 -1;39005 -2;38276 -1;38887 -1;39147 -1;40953 -1;41068 -1;41120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09611 B11712.72;18250 B11712.63;20134 B11712.2;20156 B11712.34;21130 B11712.4;24924 B11712.50;\
    28528 B11712.6;28569 B11712.36;31468 B11712.8;27439 B11712.58;28528 B11712.10;31344 B11712.38;\
    31468 B11712.12;32609 B11712.52;37090 B11712.14;38351 B11712.40;38874 B11712.16;27541 B11712.6\
    2;31628 B11712.64;29093 B11712.42;31739 B11712.65;34951 B11712.54;38378 B11712.22;37296 B11712\
    .44;39005 B11712.24;38276 B11712.60;38378 B11712.26;38887 B11712.46;39005 B11712.28;39147 B117\
    12.56;40953 B11712.30;41068 B11712.48;41120 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2799009) 67108864, degreeTerms% "09607 1;09611 \
    -1;18250 -1;20134 -1;20156 -1;21130 -1;27439 -1;28528 -2;31344 -1;31468 -2;24924 -1;28569 -1;3\
    2609 -1;37090 -1;38351 -1;38874 -1;27541 -1;31628 -1;29093 -1;31739 -1;38276 -1;38378 -2;3888\
    7 -1;39005 -2;34951 -1;37296 -1;39147 -1;40953 -1;41068 -1;41120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09611 B11712.72;18250 B11712.63;20134 B11712.2;20156 B11712.34;21130 B11712.4;24924 B11712.50;\
    28528 B11712.6;28569 B11712.36;31468 B11712.8;27439 B11712.58;28528 B11712.10;31344 B11712.38;\
    31468 B11712.12;32609 B11712.52;37090 B11712.14;38351 B11712.40;38874 B11712.16;27541 B11712.6\
    2;31628 B11712.64;29093 B11712.42;31739 B11712.65;34951 B11712.54;38378 B11712.22;37296 B11712\
    .44;39005 B11712.24;38276 B11712.60;38378 B11712.26;38887 B11712.46;39005 B11712.28;39147 B117\
    12.56;40953 B11712.30;41068 B11712.48;41120 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-14364699) 67108864, degreeTerms% "09607 1;0\
    9610 -1;18613 -1;20156 -2;21130 -1;28258 -2;28569 -2;31344 -2;31468 -2;38253 -1;38351 -2;3\
    8874 -1;27291 -1;29093 -2;31739 -1;37207 -2;37296 -2;38887 -2;39005 -2;40991 -1;41068 -2;4\
    1120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09610 B11712.0;18613 B11712.66;20156 B11712.34;20156 B11712.3;21130 B11712.4;28258 B11712\
      .78;28569 B11712.36;31344 B11712.7;31468 B11712.8;28258 B11712.37;31344 B11712.38;28569 \
      B11712.11;31468 B11712.12;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712.1\
      6;27291 B11712.75;29093 B11712.42;29093 B11712.19;31739 B11712.65;37207 B11712.82;37296 \
      B11712.44;38887 B11712.81;39005 B11712.24;37207 B11712.45;38887 B11712.46;37296 B11712.2\
      7;39005 B11712.28;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2772605) 67108864, degreeTerms% "09607 1;09609 \
    -1;22156 -1;24924 -1;27439 -1;28528 -1;28258 -1;28569 -1;31344 -1;31468 -1;23657 -1;32609 -2;3\
    7090 -1;38253 -1;38351 -2;38874 -1;28448 -1;34951 -1;38276 -1;38378 -1;37207 -1;37296 -1;3888\
    7 -1;39005 -1;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09609 B11712.72;22156 B11712.49;24924 B11712.50;27439 B11712.77;28528 B11712.6;28258 B117\
      12.78;28569 B11712.36;31344 B11712.7;31468 B11712.8;23657 B11712.69;32609 B11712.52;3260\
      9 B11712.13;37090 B11712.14;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712\
      .16;28448 B11712.53;34951 B11712.54;38276 B11712.80;38378 B11712.22;37207 B11712.82;3729\
      6 B11712.44;38887 B11712.81;39005 B11712.24;33324 B11712.70;39147 B11712.56;39147 B11712\
      .29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2772605) 67108864, degreeTerms% "09607 1;09609 \
    -1;22156 -1;27439 -1;24924 -1;28528 -1;28258 -1;31344 -1;28569 -1;31468 -1;23657 -1;32609 -2;3\
    7090 -1;38253 -1;38351 -2;38874 -1;28448 -1;38276 -1;34951 -1;38378 -1;37207 -1;38887 -1;3729\
    6 -1;39005 -1;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09609 B11712.72;22156 B11712.49;24924 B11712.50;27439 B11712.77;28528 B11712.6;28258 B117\
      12.78;28569 B11712.36;31344 B11712.7;31468 B11712.8;23657 B11712.69;32609 B11712.52;3260\
      9 B11712.13;37090 B11712.14;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712\
      .16;28448 B11712.53;34951 B11712.54;38276 B11712.80;38378 B11712.22;37207 B11712.82;3729\
      6 B11712.44;38887 B11712.81;39005 B11712.24;33324 B11712.70;39147 B11712.56;39147 B11712\
      .29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5133521) 67108864, degreeTerms% "09607 1;09608 \
    -1;25633 -1;27541 -2;31628 -1;27291 -1;29093 -2;31739 -1;28448 -2;34951 -2;38276 -2;38378 -2;3\
    7207 -2;37296 -2;38887 -2;39005 -2;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09608 B11712.0;25633 B11712.71;27541 B11712.62;27541 B11712.17;31628 B11712.64;27291 B117\
      12.75;29093 B11712.42;29093 B11712.19;31739 B11712.65;28448 B11712.53;34951 B11712.54;38\
      276 B11712.80;38378 B11712.22;37207 B11712.82;37296 B11712.44;38887 B11712.81;39005 B117\
      12.24;28448 B11712.59;38276 B11712.60;34951 B11712.25;38378 B11712.26;37207 B11712.45;38\
      887 B11712.46;37296 B11712.27;39005 B11712.28;33324 B11712.70;39147 B11712.56;39147 B117\
      12.29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-587615) 67108864, degreeTerms% "09612 1;09618 -\
    1;18252 -1;20166 -1;20174 -1;21131 -1;24986 -1;28588 -1;28599 -1;31473 -1;27555 -1;29137 -1;31\
    650 -1;31769 -1;35053 -1;37316 -1;38395 -1;39032 -1;27574 -1;31674 -1;29175 -1;31811 -1;35066 \
    -1;38404 -1;37339 -1;39057 -1;38796 -1;38954 -1;38996 -1;39824 -1;41166 -1;41319 -1;41327 -1;4\
    1441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09618 B11712.83;18252 B11712.84;20166 B11712.85;20174 B11712.86;21131 B11712.87;24986 B11712.8\
    8;28588 B11712.89;28599 B11712.90;31473 B11712.91;27555 B11712.92;29137 B11712.93;31650 B11712\
    .94;31769 B11712.95;35053 B11712.96;37316 B11712.97;38395 B11712.98;39032 B11712.99;27574 B117\
    12.100;31674 B11712.101;29175 B11712.102;31811 B11712.103;35066 B11712.104;38404 B11712.105;37\
    339 B11712.106;39057 B11712.107;38796 B11712.108;38954 B11712.109;38996 B11712.110;39824 B1171\
    2.111;41166 B11712.112;41319 B11712.113;41327 B11712.114;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-432995) 8388608, degreeTerms% "09612 1;09617 -\
    1;18633 -1;20166 -1;20414 -1;21131 -1;28281 -1;28588 -1;31349 -1;31473 -1;27302 -1;29137 -1;29\
    203 -1;31769 -1;37225 -1;37316 -1;38911 -1;39032 -1;28322 -1;31674 -1;29241 -1;31811 -1;38298 \
    -1;38404 -1;38918 -1;39057 -1;37250 -1;38954 -1;37545 -1;39824 -1;41228 -1;41319 -1;41384 -1;4\
    1441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09617 B11712.83;18633 B11712.116;20166 B11712.85;20414 B11712.117;21131 B11712.87;28281 B11712\
    .118;28588 B11712.89;31349 B11712.119;31473 B11712.91;27302 B11712.120;29137 B11712.93;29203 B\
    11712.121;31769 B11712.95;37225 B11712.122;37316 B11712.97;38911 B11712.123;39032 B11712.99;28\
    322 B11712.124;31674 B11712.101;29241 B11712.125;31811 B11712.103;38298 B11712.126;38404 B1171\
    2.105;38918 B11712.127;39057 B11712.107;37250 B11712.128;38954 B11712.109;37545 B11712.129;398\
    24 B11712.111;41228 B11712.130;41319 B11712.113;41384 B11712.131;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-89201) 16777216, degreeTerms% "09612 1;09616 -\
    1;18663 -1;20174 -1;20414 -1;21131 -1;28287 -1;28599 -1;31349 -1;31473 -1;28346 -1;31650 -1;29\
    203 -1;31769 -1;38287 -1;38395 -1;38911 -1;39032 -1;27323 -1;29175 -1;29241 -1;31811 -1;37230 \
    -1;37339 -1;38918 -1;39057 -1;37288 -1;38996 -1;37545 -1;39824 -1;41236 -1;41327 -1;41384 -1;4\
    1441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09616 B11712.83;18663 B11712.132;20174 B11712.86;20414 B11712.117;21131 B11712.87;28287 B11712\
    .133;28599 B11712.90;31349 B11712.119;31473 B11712.91;28346 B11712.134;31650 B11712.94;29203 B\
    11712.121;31769 B11712.95;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;27\
    323 B11712.136;29175 B11712.102;29241 B11712.125;31811 B11712.103;37230 B11712.137;37339 B1171\
    2.106;38918 B11712.127;39057 B11712.107;37288 B11712.138;38996 B11712.110;37545 B11712.129;398\
    24 B11712.111;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1354839) 67108864, degreeTerms% "09612 1;0\
    9615 -1;24225 -1;24986 -1;28281 -1;28588 -1;28287 -1;28599 -1;31349 -1;31473 -1;32632 -1;3\
    5053 -1;37225 -1;37316 -1;38287 -1;38395 -1;38911 -1;39032 -1;32639 -1;35066 -1;38298 -1;3\
    8404 -1;37230 -1;37339 -1;38918 -1;39057 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;4\
    1327 -1;41384 -1;41441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09615 B11712.83;24225 B11712.140;24986 B11712.88;28281 B11712.118;28588 B11712.89;28287 B11712\
    .133;28599 B11712.90;31349 B11712.119;31473 B11712.91;32632 B11712.141;35053 B11712.96;37225 B\
    11712.122;37316 B11712.97;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;32\
    639 B11712.142;35066 B11712.104;38298 B11712.126;38404 B11712.105;37230 B11712.137;37339 B1171\
    2.106;38918 B11712.127;39057 B11712.107;41135 B11712.143;41166 B11712.112;41228 B11712.130;413\
    19 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1072617) 67108864, degreeTerms% "09612 1;0\
    9614 -1;25762 -1;27555 -1;27302 -1;29137 -1;28346 -1;31650 -1;29203 -1;31769 -1;32632 -1;3\
    5053 -1;37225 -1;37316 -1;38287 -1;38395 -1;38911 -1;39032 -1;37043 -1;38796 -1;37250 -1;3\
    8954 -1;37288 -1;38996 -1;37545 -1;39824 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;4\
    1327 -1;41384 -1;41441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09614 B11712.83;25762 B11712.144;27555 B11712.92;27302 B11712.120;29137 B11712.93;28346 B11712\
    .134;31650 B11712.94;29203 B11712.121;31769 B11712.95;32632 B11712.141;35053 B11712.96;37225 B\
    11712.122;37316 B11712.97;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;37\
    043 B11712.145;38796 B11712.108;37250 B11712.128;38954 B11712.109;37288 B11712.138;38996 B1171\
    2.110;37545 B11712.129;39824 B11712.111;41135 B11712.143;41166 B11712.112;41228 B11712.130;413\
    19 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2671) 2097152, degreeTerms% "09612 1;0961\
    3 -1;25777 -1;27574 -1;28322 -1;31674 -1;27323 -1;29175 -1;29241 -1;31811 -1;32639 -1;3506\
    6 -1;38298 -1;38404 -1;37230 -1;37339 -1;38918 -1;39057 -1;37043 -1;38796 -1;37250 -1;3895\
    4 -1;37288 -1;38996 -1;37545 -1;39824 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;4132\
    7 -1;41384 -1;41441 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09613 B11712.83;25777 B11712.146;27574 B11712.100;28322 B11712.124;31674 B11712.101;27323 B117\
    12.136;29175 B11712.102;29241 B11712.125;31811 B11712.103;32639 B11712.142;35066 B11712.104;38\
    298 B11712.126;38404 B11712.105;37230 B11712.137;37339 B11712.106;38918 B11712.127;39057 B1171\
    2.107;37043 B11712.145;38796 B11712.108;37250 B11712.128;38954 B11712.109;37288 B11712.138;389\
    96 B11712.110;37545 B11712.129;39824 B11712.111;41135 B11712.143;41166 B11712.112;41228 B11712\
    .130;41319 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (645681) 67108864, degreeTerms% "09619 1;09623 -\
    1;18253 -1;20167 -2;21132 -1;24987 -1;28589 -2;31474 -1;27557 -2;29141 -2;31653 -2;31773 -2;35\
    055 -2;37318 -2;38396 -2;39034 -2;38799 -1;38958 -2;39828 -1;41167 -1;41320 -2;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09623 B11712.147;18253 B11712.84;20167 B11712.85;20167 B11712.86;21132 B11712.87;24987 B11712.\
    88;28589 B11712.89;28589 B11712.90;31474 B11712.91;27557 B11712.92;29141 B11712.93;31653 B1171\
    2.94;31773 B11712.95;35055 B11712.96;37318 B11712.97;38396 B11712.98;39034 B11712.99;27557 B11\
    712.100;31653 B11712.101;29141 B11712.102;31773 B11712.103;35055 B11712.104;38396 B11712.105;3\
    7318 B11712.106;39034 B11712.107;38799 B11712.108;38958 B11712.109;38958 B11712.110;39828 B117\
    12.111;41167 B11712.112;41320 B11712.113;41320 B11712.114;41442 B11712.115"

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

end EN.Certificate.ReplayDegreeRows.Rows11744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-171119) 8388608, degreeTerms% "09619 1;0962\
    2 -1;18637 -1;20167 -1;20417 -1;21132 -1;28282 -1;28589 -1;31350 -1;31474 -1;27305 -1;2914\
    1 -1;29207 -2;31773 -2;37226 -1;37318 -1;38912 -2;39034 -2;28325 -1;31653 -1;38288 -1;3839\
    6 -1;37254 -1;38958 -1;37549 -1;39828 -1;41229 -1;41320 -1;41385 -1;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09622 B11712.147;18637 B11712.116;20167 B11712.85;20417 B11712.117;21132 B11712.87;28282 B1171\
    2.118;28589 B11712.89;31350 B11712.119;31474 B11712.91;27305 B11712.120;29141 B11712.93;29207 \
    B11712.121;31773 B11712.95;37226 B11712.148;37318 B11712.97;38912 B11712.123;39034 B11712.99;2\
    8325 B11712.124;31653 B11712.101;29207 B11712.125;31773 B11712.103;38288 B11712.126;38396 B117\
    12.105;38912 B11712.127;39034 B11712.107;37254 B11712.128;38958 B11712.109;37549 B11712.129;39\
    828 B11712.111;41229 B11712.130;41320 B11712.113;41385 B11712.131;41442 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-171119) 8388608, degreeTerms% "09619 1;0962\
    2 -1;18637 -1;20167 -1;20417 -1;21132 -1;28282 -1;28589 -1;31350 -1;31474 -1;28325 -1;3165\
    3 -1;29207 -2;31773 -2;38288 -1;38396 -1;38912 -2;39034 -2;27305 -1;29141 -1;37226 -1;3731\
    8 -1;37254 -1;38958 -1;37549 -1;39828 -1;41229 -1;41320 -1;41385 -1;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09622 B11712.147;18637 B11712.116;20167 B11712.85;20417 B11712.117;21132 B11712.87;28282 B1171\
    2.118;28589 B11712.89;31350 B11712.119;31474 B11712.91;27305 B11712.120;29141 B11712.93;29207 \
    B11712.121;31773 B11712.95;37226 B11712.148;37318 B11712.97;38912 B11712.123;39034 B11712.99;2\
    8325 B11712.124;31653 B11712.101;29207 B11712.125;31773 B11712.103;38288 B11712.126;38396 B117\
    12.105;38912 B11712.127;39034 B11712.107;37254 B11712.128;38958 B11712.109;37549 B11712.129;39\
    828 B11712.111;41229 B11712.130;41320 B11712.113;41385 B11712.131;41442 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2942143) 67108864, degreeTerms% "09619 1;09621 \
    -1;24226 -1;24987 -1;28282 -2;28589 -2;31350 -1;31474 -1;32634 -2;35055 -2;37226 -2;37318 -2;3\
    8288 -2;38396 -2;38912 -2;39034 -2;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09621 B11712.147;24226 B11712.140;24987 B11712.88;28282 B11712.118;28589 B11712.89;28282 B1171\
    2.133;28589 B11712.90;31350 B11712.119;31474 B11712.91;32634 B11712.141;35055 B11712.96;37226 \
    B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;3\
    2634 B11712.142;35055 B11712.104;38288 B11712.126;38396 B11712.105;37226 B11712.137;37318 B117\
    12.106;38912 B11712.127;39034 B11712.107;41136 B11712.143;41167 B11712.112;41229 B11712.130;41\
    320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-188877) 33554432, degreeTerms% "09619 1;09620 -\
    1;25765 -1;27557 -1;27305 -1;29141 -1;28325 -1;31653 -1;29207 -1;31773 -1;32634 -1;35055 -1;37\
    226 -1;37318 -1;38288 -1;38396 -1;38912 -1;39034 -1;37045 -1;38799 -1;37254 -2;38958 -2;37549 \
    -1;39828 -1;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09620 B11712.147;25765 B11712.144;27557 B11712.92;27305 B11712.120;29141 B11712.93;28325 B1171\
    2.134;31653 B11712.94;29207 B11712.121;31773 B11712.95;32634 B11712.141;35055 B11712.96;37226 \
    B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;3\
    7045 B11712.145;38799 B11712.108;37254 B11712.128;38958 B11712.109;37254 B11712.138;38958 B117\
    12.110;37549 B11712.129;39828 B11712.111;41136 B11712.143;41167 B11712.112;41229 B11712.130;41\
    320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-188877) 33554432, degreeTerms% "09619 1;09620 -\
    1;25765 -1;27557 -1;28325 -1;31653 -1;27305 -1;29141 -1;29207 -1;31773 -1;32634 -1;35055 -1;38\
    288 -1;38396 -1;37226 -1;37318 -1;38912 -1;39034 -1;37045 -1;38799 -1;37254 -2;38958 -2;37549 \
    -1;39828 -1;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09620 B11712.147;25765 B11712.144;27557 B11712.92;27305 B11712.120;29141 B11712.93;28325 B1171\
    2.134;31653 B11712.94;29207 B11712.121;31773 B11712.95;32634 B11712.141;35055 B11712.96;37226 \
    B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;3\
    7045 B11712.145;38799 B11712.108;37254 B11712.128;38958 B11712.109;37254 B11712.138;38958 B117\
    12.110;37549 B11712.129;39828 B11712.111;41136 B11712.143;41167 B11712.112;41229 B11712.130;41\
    320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (199851) 67108864, degreeTerms% "09624 1;0963\
    0 -1;18254 -1;20168 -1;20176 -1;21134 -1;24988 -1;28591 -1;28602 -1;31476 -1;27556 -1;2914\
    2 -1;31654 -1;31775 -1;35046 -1;37319 -1;38397 -1;39035 -1;27576 -1;31676 -1;29178 -1;3181\
    4 -1;35061 -1;38407 -1;37341 -1;39059 -1;38803 -1;38962 -1;39001 -1;39833 -1;41168 -1;4132\
    1 -1;41329 -1;41443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09630 B11712.83;18254 B11712.84;20168 B11712.85;20176 B11712.86;21134 B11712.87;24988 B11712.8\
    8;28591 B11712.89;28602 B11712.90;31476 B11712.91;27556 B11712.92;29142 B11712.93;31654 B11712\
    .94;31775 B11712.95;35046 B11712.96;37319 B11712.97;38397 B11712.98;39035 B11712.99;27576 B117\
    12.100;31676 B11712.101;29178 B11712.102;31814 B11712.103;35061 B11712.104;38407 B11712.105;37\
    341 B11712.106;39059 B11712.107;38803 B11712.108;38962 B11712.109;39001 B11712.110;39833 B1171\
    2.111;41168 B11712.112;41321 B11712.113;41329 B11712.114;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1129595) 67108864, degreeTerms% "09624 1;09\
    629 -1;18638 -1;20168 -1;20420 -1;21134 -1;28283 -1;28591 -1;31351 -1;31476 -1;27305 -1;29\
    142 -1;29211 -1;31775 -1;37226 -1;37319 -1;38913 -1;39035 -1;28330 -1;31676 -1;29246 -1;31\
    814 -1;38300 -1;38407 -1;38920 -1;39059 -1;37257 -1;38962 -1;37553 -1;39833 -1;41230 -1;41\
    321 -1;41386 -1;41443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09629 B11712.83;18638 B11712.116;20168 B11712.85;20420 B11712.117;21134 B11712.87;28283 B11712\
    .118;28591 B11712.89;31351 B11712.119;31476 B11712.91;27305 B11712.149;29142 B11712.93;29211 B\
    11712.121;31775 B11712.95;37226 B11712.122;37319 B11712.97;38913 B11712.123;39035 B11712.99;28\
    330 B11712.124;31676 B11712.101;29246 B11712.125;31814 B11712.103;38300 B11712.126;38407 B1171\
    2.105;38920 B11712.127;39059 B11712.107;37257 B11712.128;38962 B11712.109;37553 B11712.129;398\
    33 B11712.111;41230 B11712.130;41321 B11712.113;41386 B11712.131;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-525533) 67108864, degreeTerms% "09624 1;09628 -\
    1;18665 -1;20176 -1;20420 -1;21134 -1;28289 -1;28602 -1;31351 -1;31476 -1;28349 -1;31654 -1;29\
    211 -1;31775 -1;38289 -1;38397 -1;38913 -1;39035 -1;27325 -1;29178 -1;29246 -1;31814 -1;37232 \
    -1;37341 -1;38920 -1;39059 -1;37292 -1;39001 -1;37553 -1;39833 -1;41238 -1;41329 -1;41386 -1;4\
    1443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09628 B11712.83;18665 B11712.132;20176 B11712.86;20420 B11712.117;21134 B11712.87;28289 B11712\
    .133;28602 B11712.90;31351 B11712.119;31476 B11712.91;28349 B11712.134;31654 B11712.94;29211 B\
    11712.121;31775 B11712.95;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;27\
    325 B11712.136;29178 B11712.102;29246 B11712.125;31814 B11712.103;37232 B11712.137;37341 B1171\
    2.106;38920 B11712.127;39059 B11712.107;37292 B11712.138;39001 B11712.110;37553 B11712.129;398\
    33 B11712.111;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-115891) 33554432, degreeTerms% "09624 1;09627 -\
    1;24227 -1;24988 -1;28283 -1;28591 -1;28289 -1;28602 -1;31351 -1;31476 -1;32617 -1;35046 -1;37\
    226 -1;37319 -1;38289 -1;38397 -1;38913 -1;39035 -1;32637 -1;35061 -1;38300 -1;38407 -1;37232 \
    -1;37341 -1;38920 -1;39059 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;41329 -1;41386 -1;4\
    1443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09627 B11712.83;24227 B11712.140;24988 B11712.88;28283 B11712.118;28591 B11712.89;28289 B11712\
    .133;28602 B11712.90;31351 B11712.119;31476 B11712.91;32617 B11712.141;35046 B11712.96;37226 B\
    11712.122;37319 B11712.97;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;32\
    637 B11712.142;35061 B11712.104;38300 B11712.126;38407 B11712.105;37232 B11712.137;37341 B1171\
    2.106;38920 B11712.127;39059 B11712.107;41137 B11712.143;41168 B11712.112;41230 B11712.130;413\
    21 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (477639) 67108864, degreeTerms% "09624 1;0962\
    6 -1;25741 -1;27556 -1;27305 -1;29142 -1;28349 -1;31654 -1;29211 -1;31775 -1;32617 -1;3504\
    6 -1;37226 -1;37319 -1;38289 -1;38397 -1;38913 -1;39035 -1;37047 -1;38803 -1;37257 -1;3896\
    2 -1;37292 -1;39001 -1;37553 -1;39833 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;4132\
    9 -1;41386 -1;41443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09626 B11712.83;25741 B11712.144;27556 B11712.92;27305 B11712.149;29142 B11712.93;28349 B11712\
    .134;31654 B11712.94;29211 B11712.121;31775 B11712.95;32617 B11712.141;35046 B11712.96;37226 B\
    11712.122;37319 B11712.97;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;37\
    047 B11712.145;38803 B11712.108;37257 B11712.128;38962 B11712.109;37292 B11712.138;39001 B1171\
    2.110;37553 B11712.129;39833 B11712.111;41137 B11712.143;41168 B11712.112;41230 B11712.130;413\
    21 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (403793) 67108864, degreeTerms% "09624 1;09625 -\
    1;25778 -1;27576 -1;28330 -1;31676 -1;27325 -1;29178 -1;29246 -1;31814 -1;32637 -1;35061 -1;38\
    300 -1;38407 -1;37232 -1;37341 -1;38920 -1;39059 -1;37047 -1;38803 -1;37257 -1;38962 -1;37292 \
    -1;39001 -1;37553 -1;39833 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;41329 -1;41386 -1;4\
    1443 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09625 B11712.83;25778 B11712.146;27576 B11712.100;28330 B11712.124;31676 B11712.101;27325 B117\
    12.136;29178 B11712.102;29246 B11712.125;31814 B11712.103;32637 B11712.142;35061 B11712.104;38\
    300 B11712.126;38407 B11712.105;37232 B11712.137;37341 B11712.106;38920 B11712.127;39059 B1171\
    2.107;37047 B11712.145;38803 B11712.108;37257 B11712.128;38962 B11712.109;37292 B11712.138;390\
    01 B11712.110;37553 B11712.129;39833 B11712.111;41137 B11712.143;41168 B11712.112;41230 B11712\
    .130;41321 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (167943) 16777216, degreeTerms% "09631 1;09637 -\
    1;18255 -1;20169 -1;20175 -1;21135 -1;24989 -1;28592 -1;28601 -1;31477 -1;27559 -1;29144 -1;31\
    655 -1;31776 -1;35054 -1;37320 -1;38398 -1;39036 -1;27566 -1;31675 -1;29176 -1;31813 -1;35048 \
    -1;38406 -1;37340 -1;39058 -1;38804 -1;38963 -1;39000 -1;39834 -1;41169 -1;41322 -1;41328 -1;4\
    1444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09637 B11712.83;18255 B11712.84;20169 B11712.85;20175 B11712.86;21135 B11712.87;24989 B11712.8\
    8;28592 B11712.89;28601 B11712.90;31477 B11712.91;27559 B11712.92;29144 B11712.93;31655 B11712\
    .94;31776 B11712.95;35054 B11712.96;37320 B11712.97;38398 B11712.98;39036 B11712.99;27566 B117\
    12.100;31675 B11712.101;29176 B11712.102;31813 B11712.103;35048 B11712.104;38406 B11712.105;37\
    340 B11712.106;39058 B11712.107;38804 B11712.108;38963 B11712.109;39000 B11712.110;39834 B1171\
    2.111;41169 B11712.112;41322 B11712.113;41328 B11712.114;41444 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1431703) 67108864, degreeTerms% "09631 1;0\
    9636 -1;18639 -1;20169 -1;20421 -1;21135 -1;28284 -1;28592 -1;31352 -1;31477 -1;27306 -1;2\
    9144 -1;29212 -1;31776 -1;37227 -1;37320 -1;38914 -1;39036 -1;28328 -1;31675 -1;29245 -1;3\
    1813 -1;38299 -1;38406 -1;38919 -1;39058 -1;37258 -1;38963 -1;37554 -1;39834 -1;41231 -1;4\
    1322 -1;41387 -1;41444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09636 B11712.83;18639 B11712.116;20169 B11712.85;20421 B11712.117;21135 B11712.87;28284 B11712\
    .118;28592 B11712.89;31352 B11712.119;31477 B11712.91;27306 B11712.120;29144 B11712.93;29212 B\
    11712.121;31776 B11712.95;37227 B11712.122;37320 B11712.97;38914 B11712.123;39036 B11712.99;28\
    328 B11712.124;31675 B11712.101;29245 B11712.125;31813 B11712.103;38299 B11712.126;38406 B1171\
    2.105;38919 B11712.127;39058 B11712.107;37258 B11712.128;38963 B11712.109;37554 B11712.129;398\
    34 B11712.111;41231 B11712.130;41322 B11712.113;41387 B11712.131;41444 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-6115899) 67108864, degreeTerms% "09631 1;0\
    9635 -1;18664 -1;20175 -1;20421 -1;21135 -1;28288 -1;28601 -1;31352 -1;31477 -1;28351 -1;3\
    1655 -1;29212 -1;31776 -1;38290 -1;38398 -1;38914 -1;39036 -1;27324 -1;29176 -1;29245 -1;3\
    1813 -1;37231 -1;37340 -1;38919 -1;39058 -1;37291 -1;39000 -1;37554 -1;39834 -1;41237 -1;4\
    1328 -1;41387 -1;41444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09635 B11712.83;18664 B11712.132;20175 B11712.86;20421 B11712.117;21135 B11712.87;28288 B11712\
    .133;28601 B11712.90;31352 B11712.119;31477 B11712.91;28351 B11712.134;31655 B11712.94;29212 B\
    11712.121;31776 B11712.95;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;27\
    324 B11712.136;29176 B11712.102;29245 B11712.125;31813 B11712.103;37231 B11712.150;37340 B1171\
    2.106;38919 B11712.127;39058 B11712.107;37291 B11712.138;39000 B11712.110;37554 B11712.129;398\
    34 B11712.111;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2616173) 67108864, degreeTerms% "09631 1;0\
    9634 -1;24228 -1;24989 -1;28284 -1;28592 -1;28288 -1;28601 -1;31352 -1;31477 -1;32633 -1;3\
    5054 -1;37227 -1;37320 -1;38290 -1;38398 -1;38914 -1;39036 -1;32619 -1;35048 -1;38299 -1;3\
    8406 -1;37231 -1;37340 -1;38919 -1;39058 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;4\
    1328 -1;41387 -1;41444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09634 B11712.83;24228 B11712.140;24989 B11712.88;28284 B11712.118;28592 B11712.89;28288 B11712\
    .133;28601 B11712.90;31352 B11712.119;31477 B11712.91;32633 B11712.141;35054 B11712.96;37227 B\
    11712.122;37320 B11712.97;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;32\
    619 B11712.142;35048 B11712.104;38299 B11712.126;38406 B11712.105;37231 B11712.150;37340 B1171\
    2.106;38919 B11712.127;39058 B11712.107;41138 B11712.143;41169 B11712.112;41231 B11712.130;413\
    22 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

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
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-308089) 67108864, degreeTerms% "09631 1;09\
    633 -1;25766 -1;27559 -1;27306 -1;29144 -1;28351 -1;31655 -1;29212 -1;31776 -1;32633 -1;35\
    054 -1;37227 -1;37320 -1;38290 -1;38398 -1;38914 -1;39036 -1;37049 -1;38804 -1;37258 -1;38\
    963 -1;37291 -1;39000 -1;37554 -1;39834 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;41\
    328 -1;41387 -1;41444 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "09633 B11712.83;25766 B11712.144;27559 B11712.92;27306 B11712.120;29144 B11712.93;28351 B11712\
    .134;31655 B11712.94;29212 B11712.121;31776 B11712.95;32633 B11712.141;35054 B11712.96;37227 B\
    11712.122;37320 B11712.97;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;37\
    049 B11712.145;38804 B11712.108;37258 B11712.128;38963 B11712.109;37291 B11712.138;39000 B1171\
    2.110;37554 B11712.129;39834 B11712.111;41138 B11712.143;41169 B11712.112;41231 B11712.130;413\
    22 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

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

end EN.Certificate.ReplayDegreeRows.Rows11760
end
end
