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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows14400
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P073


public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0228 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14592


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-475889) 33554432, degreeTerms% "12332 1;12334 -\
    1;21703 -1;25154 -1;25184 -2;32120 -4;23521 -2;32197 -4;38181 -4;43742 -1;43766 -2;43853 -2;43\
    907 -4;34792 -1;38482 -2;44860 -1;44892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12334 B14592.0;21703 B14592.1;23521 B14592.2;25154 B14592.3;32120 B14592.4;25184 B14592.5;3219\
    7 B14592.6;32120 B14592.7;38181 B14592.8;25184 B14592.9;32197 B14592.10;32120 B14592.11;38181 \
    B14592.12;34792 B14592.13;38482 B14592.14;43766 B14592.15;43907 B14592.16;23521 B14592.17;4374\
    2 B14592.18;32120 B14592.19;43766 B14592.20;32197 B14592.21;43853 B14592.22;38181 B14592.23;43\
    907 B14592.24;32197 B14592.25;43853 B14592.26;38181 B14592.27;43907 B14592.28;38482 B14592.29;\
    44860 B14592.30;43907 B14592.31;44892 B14592.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -\
    1;22062 -1;25184 -1;28267 -2;32197 -4;23521 -1;32120 -1;38181 -2;32037 -1;34792 -1;38247 -3;38\
    482 -3;43742 -1;43766 -1;43853 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12333 B14592.33;22062 B14592.34;23521 B14592.2;25184 B14592.35;32120 B14592.4;28267 B14592.36;\
    32197 B14592.6;32197 B14592.37;38181 B14592.8;28267 B14592.38;32197 B14592.10;32197 B14592.39;\
    38181 B14592.12;38247 B14592.40;38482 B14592.14;43853 B14592.41;43907 B14592.16;32037 B14592.4\
    2;43742 B14592.18;34792 B14592.43;43766 B14592.20;38247 B14592.44;43853 B14592.22;38482 B14592\
    .45;43907 B14592.24;38247 B14592.46;43853 B14592.26;38482 B14592.47;43907 B14592.28;44822 B145\
    92.48;44860 B14592.30;44860 B14592.49;44892 B14592.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -\
    1;22062 -1;25184 -1;28267 -2;32197 -4;23521 -1;32120 -1;38181 -2;32037 -1;34792 -1;38247 -3;38\
    482 -3;43742 -1;43766 -1;43853 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -\
    1;22062 -1;23521 -1;32037 -1;43742 -1;25184 -1;32120 -1;34792 -1;43766 -1;28267 -2;32197 -4;38\
    247 -3;43853 -3;38181 -2;38482 -3;43907 -3;44822 -1;44860 -2;44892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12333 B14592.33;22062 B14592.34;23521 B14592.2;25184 B14592.35;32120 B14592.4;28267 B14592.36;\
    32197 B14592.6;32197 B14592.37;38181 B14592.8;28267 B14592.38;32197 B14592.10;32197 B14592.39;\
    38181 B14592.12;38247 B14592.40;38482 B14592.14;43853 B14592.41;43907 B14592.16;32037 B14592.4\
    2;43742 B14592.18;34792 B14592.43;43766 B14592.20;38247 B14592.44;43853 B14592.22;38482 B14592\
    .45;43907 B14592.24;38247 B14592.46;43853 B14592.26;38482 B14592.47;43907 B14592.28;44822 B145\
    92.48;44860 B14592.30;44860 B14592.49;44892 B14592.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-859777) 33554432, degreeTerms% "12335 1;12340 -\
    1;21708 -1;23547 -1;25201 -2;32265 -2;32580 -1;38182 -1;25238 -1;32370 -1;34806 -2;38532 -2;43\
    776 -1;43972 -1;23560 -1;43828 -1;32303 -2;43912 -2;38209 -1;44172 -1;32396 -1;44831 -1;38574 \
    -2;44933 -2;44002 -1;45046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12340 B14592.50;21708 B14592.51;23547 B14592.52;25201 B14592.53;32265 B14592.54;25201 B14592.5\
    5;32265 B14592.56;32580 B14592.57;38182 B14592.58;25238 B14592.59;32370 B14592.60;34806 B14592\
    .61;38532 B14592.62;34806 B14592.63;38532 B14592.64;43776 B14592.65;43972 B14592.66;23560 B145\
    92.67;43828 B14592.68;32303 B14592.69;43912 B14592.70;32303 B14592.71;43912 B14592.72;38209 B1\
    4592.73;44172 B14592.74;32396 B14592.75;44831 B14592.76;38574 B14592.77;44933 B14592.78;38574 \
    B14592.79;44933 B14592.80;44002 B14592.81;45046 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-679655) 33554432, degreeTerms% "12335 1;12339 -\
    1;22678 -1;23547 -1;28346 -2;32265 -2;33151 -1;38182 -1;31310 -1;32370 -1;38287 -2;38532 -2;43\
    921 -1;43972 -1;38137 -1;43828 -1;38488 -2;43912 -2;40361 -1;44172 -1;44804 -1;44831 -1;44893 \
    -2;44933 -2;44992 -1;45046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12339 B14592.50;22678 B14592.83;23547 B14592.52;28346 B14592.84;32265 B14592.54;28346 B14592.8\
    5;32265 B14592.56;33151 B14592.86;38182 B14592.58;31310 B14592.87;32370 B14592.60;38287 B14592\
    .88;38532 B14592.62;38287 B14592.89;38532 B14592.64;43921 B14592.90;43972 B14592.66;38137 B145\
    92.91;43828 B14592.68;38488 B14592.92;43912 B14592.70;38488 B14592.93;43912 B14592.72;40361 B1\
    4592.94;44172 B14592.74;44804 B14592.95;44831 B14592.76;44893 B14592.96;44933 B14592.78;44893 \
    B14592.97;44933 B14592.80;44992 B14592.98;45046 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2023635) 67108864, degreeTerms% "12335 1;12\
    338 -1;22141 -1;25201 -1;28346 -1;32265 -1;23644 -1;32580 -1;33151 -1;38182 -1;32121 -1;34\
    806 -1;38287 -1;38532 -1;43749 -1;43776 -1;43921 -1;43972 -1;28366 -1;32303 -1;38488 -1;43\
    912 -1;33160 -1;38209 -1;40361 -1;44172 -1;38317 -1;38574 -1;44893 -1;44933 -1;43941 -1;44\
    002 -1;44992 -1;45046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12338 B14592.99;22141 B14592.100;25201 B14592.53;28346 B14592.84;32265 B14592.54;23644 B1\
      4592.101;32580 B14592.57;33151 B14592.86;38182 B14592.58;32121 B14592.102;34806 B14592.6\
      1;38287 B14592.88;38532 B14592.62;43749 B14592.103;43776 B14592.65;43921 B14592.90;4397\
      2 B14592.66;28366 B14592.104;32303 B14592.69;38488 B14592.92;43912 B14592.70;33160 B1459\
      2.105;38209 B14592.73;40361 B14592.94;44172 B14592.74;38317 B14592.106;38574 B14592.77;4\
      4893 B14592.96;44933 B14592.78;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B1\
      4592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2023635) 67108864, degreeTerms% "12335 1;12\
    338 -1;22141 -1;25201 -1;28346 -1;32265 -1;23644 -1;32580 -1;33151 -1;38182 -1;32121 -1;34\
    806 -1;38287 -1;38532 -1;43749 -1;43776 -1;43921 -1;43972 -1;28366 -1;32303 -1;38488 -1;43\
    912 -1;33160 -1;38209 -1;40361 -1;44172 -1;38317 -1;38574 -1;44893 -1;44933 -1;43941 -1;44\
    002 -1;44992 -1;45046 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-567733) 33554432, degreeTerms% "12335 1;12337 -\
    1;24281 -1;25238 -1;31310 -1;32370 -1;32121 -2;34806 -2;38287 -2;38532 -2;43749 -1;43776 -1;43\
    921 -1;43972 -1;31338 -1;32396 -1;44804 -1;44831 -1;38317 -2;38574 -2;44893 -2;44933 -2;43941 \
    -1;44002 -1;44992 -1;45046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12337 B14592.50;24281 B14592.108;25238 B14592.59;31310 B14592.87;32370 B14592.60;32121 B1\
      4592.102;34806 B14592.61;38287 B14592.88;38532 B14592.62;32121 B14592.109;34806 B14592.6\
      3;38287 B14592.89;38532 B14592.64;43749 B14592.103;43776 B14592.65;43921 B14592.90;4397\
      2 B14592.66;31338 B14592.110;32396 B14592.75;44804 B14592.95;44831 B14592.76;38317 B1459\
      2.106;38574 B14592.77;44893 B14592.96;44933 B14592.78;38317 B14592.111;38574 B14592.79;4\
      4893 B14592.97;44933 B14592.80;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B1\
      4592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12335 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-329543) 16777216, degreeTerms% "12335 1;12336 -\
    1;22702 -1;23560 -1;38137 -1;43828 -1;28366 -2;32303 -2;38488 -2;43912 -2;33160 -1;38209 -1;40\
    361 -1;44172 -1;31338 -1;32396 -1;44804 -1;44831 -1;38317 -2;38574 -2;44893 -2;44933 -2;43941 \
    -1;44002 -1;44992 -1;45046 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12336 B14592.50;22702 B14592.112;23560 B14592.67;38137 B14592.91;43828 B14592.68;28366 B1\
      4592.104;32303 B14592.69;38488 B14592.92;43912 B14592.70;28366 B14592.113;32303 B14592.7\
      1;38488 B14592.93;43912 B14592.72;33160 B14592.105;38209 B14592.73;40361 B14592.94;4417\
      2 B14592.74;31338 B14592.110;32396 B14592.75;44804 B14592.95;44831 B14592.76;38317 B1459\
      2.106;38574 B14592.77;44893 B14592.96;44933 B14592.78;38317 B14592.111;38574 B14592.79;4\
      4893 B14592.97;44933 B14592.80;43941 B14592.107;44002 B14592.81;44992 B14592.98;45046 B1\
      4592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-518853) 33554432, degreeTerms% "12341 1;12\
    347 -1;21709 -1;23548 -1;25193 -1;32266 -1;25202 -1;32267 -1;32565 -1;38183 -1;25239 -1;32\
    371 -1;34800 -1;38533 -1;34808 -1;38535 -1;43777 -1;43974 -1;23555 -1;43822 -1;32279 -1;43\
    879 -1;32288 -1;43900 -1;38194 -1;44161 -1;32382 -1;44832 -1;38547 -1;44934 -1;38566 -1;44\
    935 -1;43993 -1;45047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12347 B14592.50;21709 B14592.51;23548 B14592.52;25193 B14592.53;32266 B14592.54;25202 B14592.5\
    5;32267 B14592.56;32565 B14592.57;38183 B14592.58;25239 B14592.59;32371 B14592.60;34800 B14592\
    .61;38533 B14592.62;34808 B14592.63;38535 B14592.64;43777 B14592.65;43974 B14592.66;23555 B145\
    92.67;43822 B14592.68;32279 B14592.69;43879 B14592.70;32288 B14592.71;43900 B14592.72;38194 B1\
    4592.73;44161 B14592.74;32382 B14592.75;44832 B14592.76;38547 B14592.77;44934 B14592.78;38566 \
    B14592.79;44935 B14592.80;43993 B14592.81;45047 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-518829) 67108864, degreeTerms% "12341 1;12\
    346 -1;22681 -1;23548 -1;28325 -1;32266 -1;28349 -1;32267 -1;33133 -1;38183 -1;31313 -1;32\
    371 -1;38288 -1;38533 -1;38289 -1;38535 -1;43922 -1;43974 -1;38141 -1;43822 -1;38461 -1;43\
    879 -1;38479 -1;43900 -1;40353 -1;44161 -1;44805 -1;44832 -1;44894 -1;44934 -1;44895 -1;44\
    935 -1;44993 -1;45047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12346 B14592.50;22681 B14592.83;23548 B14592.52;28325 B14592.84;32266 B14592.54;28349 B14592.8\
    5;32267 B14592.56;33133 B14592.86;38183 B14592.58;31313 B14592.87;32371 B14592.60;38288 B14592\
    .88;38533 B14592.62;38289 B14592.89;38535 B14592.64;43922 B14592.90;43974 B14592.66;38141 B145\
    92.114;43822 B14592.68;38461 B14592.92;43879 B14592.70;38479 B14592.93;43900 B14592.72;40353 B\
    14592.94;44161 B14592.74;44805 B14592.115;44832 B14592.76;44894 B14592.96;44934 B14592.78;4489\
    5 B14592.97;44935 B14592.80;44993 B14592.98;45047 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-514241) 33554432, degreeTerms% "12341 1;12\
    345 -1;22121 -1;25193 -1;28325 -1;32266 -1;23636 -1;32565 -1;33133 -1;38183 -1;32096 -1;34\
    800 -1;38288 -1;38533 -1;43750 -1;43777 -1;43922 -1;43974 -1;28330 -1;32279 -1;38461 -1;43\
    879 -1;33136 -1;38194 -1;40353 -1;44161 -1;38300 -1;38547 -1;44894 -1;44934 -1;43932 -1;43\
    993 -1;44993 -1;45047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12345 B14592.50;22121 B14592.100;25193 B14592.53;28325 B14592.84;32266 B14592.54;23636 B1\
      4592.101;32565 B14592.57;33133 B14592.86;38183 B14592.58;32096 B14592.102;34800 B14592.6\
      1;38288 B14592.88;38533 B14592.62;43750 B14592.103;43777 B14592.65;43922 B14592.90;4397\
      4 B14592.66;28330 B14592.104;32279 B14592.69;38461 B14592.92;43879 B14592.70;33136 B1459\
      2.105;38194 B14592.73;40353 B14592.94;44161 B14592.74;38300 B14592.106;38547 B14592.77;4\
      4894 B14592.96;44934 B14592.78;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B1\
      4592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-106549) 4194304, degreeTerms% "12341 1;12344 -\
    1;22136 -1;25202 -1;28349 -1;32267 -1;23636 -1;32565 -1;33133 -1;38183 -1;32123 -1;34808 -1;38\
    289 -1;38535 -1;43750 -1;43777 -1;43922 -1;43974 -1;28363 -1;32288 -1;38479 -1;43900 -1;33136 \
    -1;38194 -1;40353 -1;44161 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;43993 -1;44993 -1;4\
    5047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12344 B14592.50;22136 B14592.116;25202 B14592.55;28349 B14592.85;32267 B14592.56;23636 B1\
      4592.101;32565 B14592.57;33133 B14592.86;38183 B14592.58;32123 B14592.109;34808 B14592.6\
      3;38289 B14592.89;38535 B14592.64;43750 B14592.103;43777 B14592.65;43922 B14592.90;4397\
      4 B14592.66;28363 B14592.113;32288 B14592.71;38479 B14592.93;43900 B14592.72;33136 B1459\
      2.105;38194 B14592.73;40353 B14592.94;44161 B14592.74;38309 B14592.111;38566 B14592.79;4\
      4895 B14592.97;44935 B14592.80;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B1\
      4592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1057917) 67108864, degreeTerms% "12341 1;1\
    2343 -1;24282 -1;25239 -1;31313 -1;32371 -1;32096 -1;34800 -1;38288 -1;38533 -1;32123 -1;3\
    4808 -1;38289 -1;38535 -1;43750 -1;43777 -1;43922 -1;43974 -1;31333 -1;32382 -1;44805 -1;4\
    4832 -1;38300 -1;38547 -1;44894 -1;44934 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;4\
    3993 -1;44993 -1;45047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12343 B14592.50;24282 B14592.108;25239 B14592.59;31313 B14592.87;32371 B14592.60;32096 B14592.\
    102;34800 B14592.61;38288 B14592.88;38533 B14592.62;32123 B14592.109;34808 B14592.63;38289 B14\
    592.89;38535 B14592.64;43750 B14592.103;43777 B14592.65;43922 B14592.90;43974 B14592.66;31333 \
    B14592.110;32382 B14592.75;44805 B14592.115;44832 B14592.76;38300 B14592.106;38547 B14592.77;4\
    4894 B14592.96;44934 B14592.78;38309 B14592.111;38566 B14592.79;44895 B14592.97;44935 B14592.8\
    0;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12341 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-16215) 67108864, degreeTerms% "12341 1;12342 -\
    1;22698 -1;23555 -1;38141 -1;43822 -1;28330 -1;32279 -1;38461 -1;43879 -1;28363 -1;32288 -1;38\
    479 -1;43900 -1;33136 -1;38194 -1;40353 -1;44161 -1;31333 -1;32382 -1;44805 -1;44832 -1;38300 \
    -1;38547 -1;44894 -1;44934 -1;38309 -1;38566 -1;44895 -1;44935 -1;43932 -1;43993 -1;44993 -1;4\
    5047 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12342 B14592.50;22698 B14592.112;23555 B14592.67;38141 B14592.114;43822 B14592.68;28330 B\
      14592.104;32279 B14592.69;38461 B14592.92;43879 B14592.70;28363 B14592.113;32288 B14592.\
      71;38479 B14592.93;43900 B14592.72;33136 B14592.105;38194 B14592.73;40353 B14592.94;4416\
      1 B14592.74;31333 B14592.110;32382 B14592.75;44805 B14592.115;44832 B14592.76;38300 B145\
      92.106;38547 B14592.77;44894 B14592.96;44934 B14592.78;38309 B14592.111;38566 B14592.79;\
      44895 B14592.97;44935 B14592.80;43932 B14592.107;43993 B14592.81;44993 B14592.98;45047 B\
      14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14608


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1562741) 67108864, degreeTerms% "12348 1;12352 \
    -1;21710 -1;23549 -2;25203 -2;32269 -4;32581 -1;38185 -2;25240 -1;32373 -2;34807 -2;38536 -4;4\
    3778 -1;43975 -2;43829 -1;43913 -2;44173 -1;44833 -1;44936 -2;45048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12352 B14592.50;21710 B14592.51;23549 B14592.52;25203 B14592.53;32269 B14592.54;25203 B14592.5\
    5;32269 B14592.56;32581 B14592.57;38185 B14592.58;25240 B14592.59;32373 B14592.60;34807 B14592\
    .61;38536 B14592.62;34807 B14592.63;38536 B14592.64;43778 B14592.65;43975 B14592.66;23549 B145\
    92.67;43829 B14592.68;32269 B14592.69;43913 B14592.70;32269 B14592.71;43913 B14592.72;38185 B1\
    4592.73;44173 B14592.74;32373 B14592.75;44833 B14592.76;38536 B14592.77;44936 B14592.78;38536 \
    B14592.79;44936 B14592.80;43975 B14592.81;45048 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-184841) 8388608, degreeTerms% "12348 1;1234\
    9 -1;22682 -1;23549 -1;28351 -2;32269 -2;33154 -1;38185 -1;31314 -1;32373 -1;38290 -2;3853\
    6 -2;43923 -1;43975 -1;38139 -1;43829 -1;38490 -2;43913 -2;40363 -1;44173 -1;44806 -1;4483\
    3 -1;44896 -2;44936 -2;44994 -1;45048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12349 B14592.117;22682 B14592.83;23549 B14592.52;28351 B14592.84;32269 B14592.54;28351 B14592.\
    85;32269 B14592.56;33154 B14592.86;38185 B14592.58;31314 B14592.87;32373 B14592.60;38290 B1459\
    2.88;38536 B14592.62;38290 B14592.89;38536 B14592.64;43923 B14592.90;43975 B14592.66;38139 B14\
    592.91;43829 B14592.68;38490 B14592.92;43913 B14592.70;38490 B14592.93;43913 B14592.72;40363 B\
    14592.94;44173 B14592.74;44806 B14592.95;44833 B14592.76;44896 B14592.96;44936 B14592.78;4489\
    6 B14592.97;44936 B14592.80;44994 B14592.98;45048 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1499549) 67108864, degreeTerms% "12348 1;12351 \
    -1;22142 -1;25203 -1;28351 -2;32269 -2;23645 -1;32581 -1;33154 -2;38185 -2;32122 -1;34807 -1;3\
    8290 -2;38536 -2;43751 -1;43778 -1;43923 -2;43975 -2;38490 -1;43913 -1;40363 -1;44173 -1;4489\
    6 -1;44936 -1;44994 -1;45048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12351 B14592.99;22142 B14592.100;25203 B14592.53;28351 B14592.84;32269 B14592.54;23645 B1\
      4592.101;32581 B14592.57;33154 B14592.86;38185 B14592.58;32122 B14592.102;34807 B14592.6\
      1;38290 B14592.88;38536 B14592.62;43751 B14592.103;43778 B14592.65;43923 B14592.90;4397\
      5 B14592.66;28351 B14592.104;32269 B14592.69;38490 B14592.92;43913 B14592.70;33154 B1459\
      2.105;38185 B14592.73;40363 B14592.94;44173 B14592.74;38290 B14592.106;38536 B14592.77;4\
      4896 B14592.96;44936 B14592.78;43923 B14592.107;43975 B14592.81;44994 B14592.98;45048 B1\
      4592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1499549) 67108864, degreeTerms% "12348 1;12351 \
    -1;22142 -1;25203 -1;28351 -2;32269 -2;23645 -1;32581 -1;33154 -2;38185 -2;32122 -1;34807 -1;3\
    8290 -2;38536 -2;43751 -1;43778 -1;43923 -2;43975 -2;38490 -1;43913 -1;40363 -1;44173 -1;4489\
    6 -1;44936 -1;44994 -1;45048 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2986825) 33554432, degreeTerms% "12348 1;12350 \
    -1;24283 -1;25240 -1;31314 -2;32373 -2;32122 -2;34807 -2;38290 -4;38536 -4;43751 -1;43778 -1;4\
    3923 -2;43975 -2;44806 -1;44833 -1;44896 -2;44936 -2;44994 -1;45048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12350 B14592.50;24283 B14592.108;25240 B14592.59;31314 B14592.87;32373 B14592.60;32122 B1\
      4592.102;34807 B14592.61;38290 B14592.88;38536 B14592.62;32122 B14592.109;34807 B14592.6\
      3;38290 B14592.89;38536 B14592.64;43751 B14592.103;43778 B14592.65;43923 B14592.90;4397\
      5 B14592.66;31314 B14592.110;32373 B14592.75;44806 B14592.95;44833 B14592.76;38290 B1459\
      2.106;38536 B14592.77;44896 B14592.96;44936 B14592.78;38290 B14592.111;38536 B14592.79;4\
      4896 B14592.97;44936 B14592.80;43923 B14592.107;43975 B14592.81;44994 B14592.98;45048 B1\
      4592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12348 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-184841) 8388608, degreeTerms% "12348 1;1234\
    9 -1;22682 -1;23549 -1;38139 -1;43829 -1;28351 -2;32269 -2;38490 -2;43913 -2;33154 -1;3818\
    5 -1;40363 -1;44173 -1;31314 -1;32373 -1;44806 -1;44833 -1;38290 -2;38536 -2;44896 -2;4493\
    6 -2;43923 -1;43975 -1;44994 -1;45048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12349 B14592.117;22682 B14592.83;23549 B14592.52;28351 B14592.84;32269 B14592.54;28351 B14592.\
    85;32269 B14592.56;33154 B14592.86;38185 B14592.58;31314 B14592.87;32373 B14592.60;38290 B1459\
    2.88;38536 B14592.62;38290 B14592.89;38536 B14592.64;43923 B14592.90;43975 B14592.66;38139 B14\
    592.91;43829 B14592.68;38490 B14592.92;43913 B14592.70;38490 B14592.93;43913 B14592.72;40363 B\
    14592.94;44173 B14592.74;44806 B14592.95;44833 B14592.76;44896 B14592.96;44936 B14592.78;4489\
    6 B14592.97;44936 B14592.80;44994 B14592.98;45048 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-400761) 33554432, degreeTerms% "12353 1;12358 -\
    1;21712 -1;23550 -1;25208 -2;32271 -2;32583 -1;38187 -1;25244 -1;32375 -1;34812 -2;38538 -2;43\
    779 -1;43977 -1;23562 -1;43830 -1;32305 -2;43916 -2;38211 -1;44176 -1;32398 -1;44837 -1;38576 \
    -2;44941 -2;44004 -1;45049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12358 B14592.50;21712 B14592.51;23550 B14592.52;25208 B14592.53;32271 B14592.54;25208 B14592.5\
    5;32271 B14592.56;32583 B14592.57;38187 B14592.58;25244 B14592.59;32375 B14592.60;34812 B14592\
    .61;38538 B14592.62;34812 B14592.63;38538 B14592.64;43779 B14592.65;43977 B14592.66;23562 B145\
    92.67;43830 B14592.68;32305 B14592.69;43916 B14592.70;32305 B14592.71;43916 B14592.72;38211 B1\
    4592.73;44176 B14592.74;32398 B14592.75;44837 B14592.76;38576 B14592.77;44941 B14592.78;38576 \
    B14592.79;44941 B14592.80;44004 B14592.81;45049 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-232239) 67108864, degreeTerms% "12353 1;12357 -\
    1;22679 -1;23550 -1;28347 -2;32271 -2;33152 -1;38187 -1;31312 -1;32375 -1;38292 -2;38538 -2;43\
    925 -1;43977 -1;38132 -1;43830 -1;38486 -2;43916 -2;40360 -1;44176 -1;44810 -1;44837 -1;44901 \
    -2;44941 -2;44995 -1;45049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12357 B14592.50;22679 B14592.83;23550 B14592.52;28347 B14592.84;32271 B14592.54;28347 B14592.8\
    5;32271 B14592.56;33152 B14592.86;38187 B14592.58;31312 B14592.87;32375 B14592.60;38292 B14592\
    .88;38538 B14592.62;38292 B14592.89;38538 B14592.64;43925 B14592.90;43977 B14592.66;38132 B145\
    92.91;43830 B14592.68;38486 B14592.92;43916 B14592.70;38486 B14592.93;43916 B14592.72;40360 B1\
    4592.94;44176 B14592.74;44810 B14592.95;44837 B14592.76;44901 B14592.96;44941 B14592.78;44901 \
    B14592.97;44941 B14592.80;44995 B14592.98;45049 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-481497) 67108864, degreeTerms% "12353 1;12356 -\
    1;22143 -1;25208 -1;28347 -1;32271 -1;23646 -1;32583 -1;33152 -1;38187 -1;32124 -1;34812 -1;38\
    292 -1;38538 -1;43752 -1;43779 -1;43925 -1;43977 -1;28356 -1;32305 -1;38486 -1;43916 -1;33157 \
    -1;38211 -1;40360 -1;44176 -1;38319 -1;38576 -1;44901 -1;44941 -1;43943 -1;44004 -1;44995 -1;4\
    5049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12356 B14592.99;22143 B14592.100;25208 B14592.53;28347 B14592.84;32271 B14592.54;23646 B1\
      4592.101;32583 B14592.57;33152 B14592.86;38187 B14592.58;32124 B14592.102;34812 B14592.6\
      1;38292 B14592.88;38538 B14592.62;43752 B14592.103;43779 B14592.65;43925 B14592.90;4397\
      7 B14592.66;28356 B14592.104;32305 B14592.69;38486 B14592.92;43916 B14592.70;33157 B1459\
      2.105;38211 B14592.73;40360 B14592.94;44176 B14592.74;38319 B14592.106;38576 B14592.77;4\
      4901 B14592.96;44941 B14592.78;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B1\
      4592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-481497) 67108864, degreeTerms% "12353 1;12356 -\
    1;22143 -1;25208 -1;28347 -1;32271 -1;23646 -1;32583 -1;33152 -1;38187 -1;32124 -1;34812 -1;38\
    292 -1;38538 -1;43752 -1;43779 -1;43925 -1;43977 -1;28356 -1;32305 -1;38486 -1;43916 -1;33157 \
    -1;38211 -1;40360 -1;44176 -1;38319 -1;38576 -1;44901 -1;44941 -1;43943 -1;44004 -1;44995 -1;4\
    5049 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (175493) 33554432, degreeTerms% "12353 1;12355 -\
    1;24284 -1;25244 -1;31312 -1;32375 -1;32124 -2;34812 -2;38292 -2;38538 -2;43752 -1;43779 -1;43\
    925 -1;43977 -1;31327 -1;32398 -1;44810 -1;44837 -1;38319 -2;38576 -2;44901 -2;44941 -2;43943 \
    -1;44004 -1;44995 -1;45049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12355 B14592.50;24284 B14592.108;25244 B14592.59;31312 B14592.87;32375 B14592.60;32124 B1\
      4592.102;34812 B14592.61;38292 B14592.88;38538 B14592.62;32124 B14592.109;34812 B14592.6\
      3;38292 B14592.89;38538 B14592.64;43752 B14592.103;43779 B14592.65;43925 B14592.90;4397\
      7 B14592.66;31327 B14592.110;32398 B14592.75;44810 B14592.95;44837 B14592.76;38319 B1459\
      2.106;38576 B14592.77;44901 B14592.96;44941 B14592.78;38319 B14592.111;38576 B14592.79;4\
      4901 B14592.97;44941 B14592.80;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B1\
      4592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12353 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-232863) 16777216, degreeTerms% "12353 1;12354 \
    -1;22688 -1;23562 -1;38132 -1;43830 -1;28356 -2;32305 -2;38486 -2;43916 -2;33157 -1;38211 -1;4\
    0360 -1;44176 -1;31327 -1;32398 -1;44810 -1;44837 -1;38319 -2;38576 -2;44901 -2;44941 -2;4394\
    3 -1;44004 -1;44995 -1;45049 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12354 B14592.50;22688 B14592.112;23562 B14592.67;38132 B14592.91;43830 B14592.68;28356 B1\
      4592.104;32305 B14592.69;38486 B14592.92;43916 B14592.70;28356 B14592.113;32305 B14592.7\
      1;38486 B14592.93;43916 B14592.72;33157 B14592.105;38211 B14592.73;40360 B14592.94;4417\
      6 B14592.74;31327 B14592.110;32398 B14592.75;44810 B14592.95;44837 B14592.76;38319 B1459\
      2.106;38576 B14592.77;44901 B14592.96;44941 B14592.78;38319 B14592.111;38576 B14592.79;4\
      4901 B14592.97;44941 B14592.80;43943 B14592.107;44004 B14592.81;44995 B14592.98;45049 B1\
      4592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-109845) 8388608, degreeTerms% "12359 1;12364 -\
    1;21713 -1;23551 -1;25205 -2;32272 -2;32556 -1;38188 -1;25245 -1;32378 -1;34810 -2;38541 -2;43\
    780 -1;43980 -1;23564 -1;43816 -1;32306 -2;43870 -2;38212 -1;44152 -1;32401 -1;44839 -1;38579 \
    -2;44943 -2;44007 -1;45050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12364 B14592.50;21713 B14592.51;23551 B14592.52;25205 B14592.53;32272 B14592.54;25205 B14592.5\
    5;32272 B14592.56;32556 B14592.57;38188 B14592.58;25245 B14592.59;32378 B14592.60;34810 B14592\
    .61;38541 B14592.62;34810 B14592.63;38541 B14592.64;43780 B14592.65;43980 B14592.66;23564 B145\
    92.67;43816 B14592.68;32306 B14592.69;43870 B14592.70;32306 B14592.71;43870 B14592.72;38212 B1\
    4592.73;44152 B14592.74;32401 B14592.75;44839 B14592.76;38579 B14592.77;44943 B14592.78;38579 \
    B14592.79;44943 B14592.80;44007 B14592.81;45050 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-348881) 33554432, degreeTerms% "12359 1;12363 \
    -1;22683 -1;23551 -1;28316 -2;32272 -2;33123 -1;38188 -1;31317 -1;32378 -1;38295 -2;38541 -2;4\
    3928 -1;43980 -1;38135 -1;43816 -1;38453 -2;43870 -2;40345 -1;44152 -1;44812 -1;44839 -1;4490\
    3 -2;44943 -2;44996 -1;45050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12363 B14592.50;22683 B14592.83;23551 B14592.52;28316 B14592.84;32272 B14592.54;28316 B14592.8\
    5;32272 B14592.56;33123 B14592.86;38188 B14592.58;31317 B14592.87;32378 B14592.60;38295 B14592\
    .88;38541 B14592.62;38295 B14592.89;38541 B14592.64;43928 B14592.90;43980 B14592.66;38135 B145\
    92.114;43816 B14592.68;38453 B14592.92;43870 B14592.70;38453 B14592.93;43870 B14592.72;40345 B\
    14592.94;44152 B14592.74;44812 B14592.95;44839 B14592.76;44903 B14592.96;44943 B14592.78;4490\
    3 B14592.97;44943 B14592.80;44996 B14592.98;45050 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-454297) 67108864, degreeTerms% "12359 1;12\
    362 -1;22114 -1;25205 -1;28316 -1;32272 -1;23630 -1;32556 -1;33123 -1;38188 -1;32103 -1;34\
    810 -1;38295 -1;38541 -1;43753 -1;43780 -1;43928 -1;43980 -1;28321 -1;32306 -1;38453 -1;43\
    870 -1;33126 -1;38212 -1;40345 -1;44152 -1;38322 -1;38579 -1;44903 -1;44943 -1;43946 -1;44\
    007 -1;44996 -1;45050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12362 B14592.99;22114 B14592.100;25205 B14592.53;28316 B14592.84;32272 B14592.54;23630 B1\
      4592.101;32556 B14592.57;33123 B14592.86;38188 B14592.58;32103 B14592.102;34810 B14592.6\
      1;38295 B14592.88;38541 B14592.62;43753 B14592.103;43780 B14592.65;43928 B14592.90;4398\
      0 B14592.66;28321 B14592.104;32306 B14592.69;38453 B14592.92;43870 B14592.70;33126 B1459\
      2.105;38212 B14592.73;40345 B14592.94;44152 B14592.74;38322 B14592.106;38579 B14592.77;4\
      4903 B14592.96;44943 B14592.78;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B1\
      4592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-454297) 67108864, degreeTerms% "12359 1;12\
    362 -1;22114 -1;25205 -1;28316 -1;32272 -1;23630 -1;32556 -1;33123 -1;38188 -1;32103 -1;34\
    810 -1;38295 -1;38541 -1;43753 -1;43780 -1;43928 -1;43980 -1;28321 -1;32306 -1;38453 -1;43\
    870 -1;33126 -1;38212 -1;40345 -1;44152 -1;38322 -1;38579 -1;44903 -1;44943 -1;43946 -1;44\
    007 -1;44996 -1;45050 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14624


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-199133) 8388608, degreeTerms% "12359 1;1236\
    1 -1;24285 -1;25245 -1;31317 -1;32378 -1;32103 -2;34810 -2;38295 -2;38541 -2;43753 -1;4378\
    0 -1;43928 -1;43980 -1;31341 -1;32401 -1;44812 -1;44839 -1;38322 -2;38579 -2;44903 -2;4494\
    3 -2;43946 -1;44007 -1;44996 -1;45050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12361 B14592.50;24285 B14592.108;25245 B14592.59;31317 B14592.87;32378 B14592.60;32103 B1\
      4592.102;34810 B14592.61;38295 B14592.88;38541 B14592.62;32103 B14592.109;34810 B14592.6\
      3;38295 B14592.89;38541 B14592.64;43753 B14592.103;43780 B14592.65;43928 B14592.90;4398\
      0 B14592.66;31341 B14592.110;32401 B14592.75;44812 B14592.95;44839 B14592.76;38322 B1459\
      2.106;38579 B14592.77;44903 B14592.96;44943 B14592.78;38322 B14592.111;38579 B14592.79;4\
      4903 B14592.97;44943 B14592.80;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B1\
      4592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12359 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-256573) 67108864, degreeTerms% "12359 1;12360 -\
    1;22703 -1;23564 -1;38135 -1;43816 -1;28321 -2;32306 -2;38453 -2;43870 -2;33126 -1;38212 -1;40\
    345 -1;44152 -1;31341 -1;32401 -1;44812 -1;44839 -1;38322 -2;38579 -2;44903 -2;44943 -2;43946 \
    -1;44007 -1;44996 -1;45050 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12360 B14592.50;22703 B14592.112;23564 B14592.67;38135 B14592.114;43816 B14592.68;28321 B14592\
    .104;32306 B14592.69;38453 B14592.92;43870 B14592.70;28321 B14592.113;32306 B14592.71;38453 B1\
    4592.93;43870 B14592.72;33126 B14592.105;38212 B14592.73;40345 B14592.94;44152 B14592.74;3134\
    1 B14592.110;32401 B14592.75;44812 B14592.95;44839 B14592.76;38322 B14592.106;38579 B14592.77;\
    44903 B14592.96;44943 B14592.78;38322 B14592.111;38579 B14592.79;44903 B14592.97;44943 B14592.\
    80;43946 B14592.107;44007 B14592.81;44996 B14592.98;45050 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1467241) 67108864, degreeTerms% "12365 1;12\
    371 -1;21714 -1;23552 -1;25206 -1;32273 -1;25209 -1;32275 -1;32577 -1;38190 -1;25242 -1;32\
    376 -1;34809 -1;38539 -1;34811 -1;38543 -1;43781 -1;43981 -1;23565 -1;43826 -1;32307 -1;43\
    894 -1;32309 -1;43905 -1;38214 -1;44167 -1;32399 -1;44838 -1;38577 -1;44942 -1;38581 -1;44\
    944 -1;44008 -1;45051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12371 B14592.50;21714 B14592.51;23552 B14592.52;25206 B14592.53;32273 B14592.54;25209 B14592.5\
    5;32275 B14592.56;32577 B14592.57;38190 B14592.58;25242 B14592.59;32376 B14592.60;34809 B14592\
    .61;38539 B14592.62;34811 B14592.63;38543 B14592.64;43781 B14592.65;43981 B14592.66;23565 B145\
    92.67;43826 B14592.68;32307 B14592.69;43894 B14592.70;32309 B14592.71;43905 B14592.72;38214 B1\
    4592.73;44167 B14592.74;32399 B14592.75;44838 B14592.76;38577 B14592.77;44942 B14592.78;38581 \
    B14592.79;44944 B14592.80;44008 B14592.81;45051 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-387423) 16777216, degreeTerms% "12365 1;12370 -\
    1;22684 -1;23552 -1;28333 -1;32273 -1;28350 -1;32275 -1;33147 -1;38190 -1;31315 -1;32376 -1;38\
    293 -1;38539 -1;38297 -1;38543 -1;43929 -1;43981 -1;38142 -1;43826 -1;38474 -1;43894 -1;38483 \
    -1;43905 -1;40358 -1;44167 -1;44811 -1;44838 -1;44902 -1;44942 -1;44904 -1;44944 -1;44997 -1;4\
    5051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12370 B14592.50;22684 B14592.83;23552 B14592.52;28333 B14592.84;32273 B14592.54;28350 B14592.8\
    5;32275 B14592.56;33147 B14592.86;38190 B14592.58;31315 B14592.87;32376 B14592.60;38293 B14592\
    .88;38539 B14592.62;38297 B14592.89;38543 B14592.64;43929 B14592.90;43981 B14592.66;38142 B145\
    92.91;43826 B14592.68;38474 B14592.92;43894 B14592.70;38483 B14592.93;43905 B14592.72;40358 B1\
    4592.94;44167 B14592.74;44811 B14592.95;44838 B14592.76;44902 B14592.96;44942 B14592.78;44904 \
    B14592.97;44944 B14592.80;44997 B14592.98;45051 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-883523) 67108864, degreeTerms% "12365 1;12369 -\
    1;22127 -1;25206 -1;28333 -1;32273 -1;23642 -1;32577 -1;33147 -1;38190 -1;32088 -1;34809 -1;38\
    293 -1;38539 -1;43754 -1;43781 -1;43929 -1;43981 -1;28338 -1;32307 -1;38474 -1;43894 -1;33150 \
    -1;38214 -1;40358 -1;44167 -1;38320 -1;38577 -1;44902 -1;44942 -1;43947 -1;44008 -1;44997 -1;4\
    5051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12369 B14592.50;22127 B14592.100;25206 B14592.53;28333 B14592.84;32273 B14592.54;23642 B1\
      4592.101;32577 B14592.57;33147 B14592.86;38190 B14592.58;32088 B14592.102;34809 B14592.6\
      1;38293 B14592.88;38539 B14592.62;43754 B14592.103;43781 B14592.65;43929 B14592.90;4398\
      1 B14592.66;28338 B14592.104;32307 B14592.69;38474 B14592.92;43894 B14592.70;33150 B1459\
      2.105;38214 B14592.73;40358 B14592.94;44167 B14592.74;38320 B14592.106;38577 B14592.77;4\
      4902 B14592.96;44942 B14592.78;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B1\
      4592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-844539) 33554432, degreeTerms% "12365 1;12368 -\
    1;22139 -1;25209 -1;28350 -1;32275 -1;23642 -1;32577 -1;33147 -1;38190 -1;32114 -1;34811 -1;38\
    297 -1;38543 -1;43754 -1;43781 -1;43929 -1;43981 -1;28365 -1;32309 -1;38483 -1;43905 -1;33150 \
    -1;38214 -1;40358 -1;44167 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44008 -1;44997 -1;4\
    5051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12368 B14592.50;22139 B14592.116;25209 B14592.55;28350 B14592.85;32275 B14592.56;23642 B1\
      4592.101;32577 B14592.57;33147 B14592.86;38190 B14592.58;32114 B14592.109;34811 B14592.6\
      3;38297 B14592.89;38543 B14592.64;43754 B14592.103;43781 B14592.65;43929 B14592.90;4398\
      1 B14592.66;28365 B14592.113;32309 B14592.71;38483 B14592.93;43905 B14592.72;33150 B1459\
      2.105;38214 B14592.73;40358 B14592.94;44167 B14592.74;38324 B14592.111;38581 B14592.79;4\
      4904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B1\
      4592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1150009) 67108864, degreeTerms% "12365 1;12\
    367 -1;24271 -1;25242 -1;31315 -1;32376 -1;32088 -1;34809 -1;38293 -1;38539 -1;32114 -1;34\
    811 -1;38297 -1;38543 -1;43754 -1;43781 -1;43929 -1;43981 -1;31339 -1;32399 -1;44811 -1;44\
    838 -1;38320 -1;38577 -1;44902 -1;44942 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44\
    008 -1;44997 -1;45051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12367 B14592.50;24271 B14592.108;25242 B14592.59;31315 B14592.87;32376 B14592.60;32088 B1\
      4592.102;34809 B14592.61;38293 B14592.88;38539 B14592.62;32114 B14592.109;34811 B14592.6\
      3;38297 B14592.89;38543 B14592.64;43754 B14592.103;43781 B14592.65;43929 B14592.90;4398\
      1 B14592.66;31339 B14592.110;32399 B14592.75;44811 B14592.95;44838 B14592.76;38320 B1459\
      2.106;38577 B14592.77;44902 B14592.96;44942 B14592.78;38324 B14592.111;38581 B14592.79;4\
      4904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B1\
      4592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12365 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1036533) 67108864, degreeTerms% "12365 1;12\
    366 -1;22704 -1;23565 -1;38142 -1;43826 -1;28338 -1;32307 -1;38474 -1;43894 -1;28365 -1;32\
    309 -1;38483 -1;43905 -1;33150 -1;38214 -1;40358 -1;44167 -1;31339 -1;32399 -1;44811 -1;44\
    838 -1;38320 -1;38577 -1;44902 -1;44942 -1;38324 -1;38581 -1;44904 -1;44944 -1;43947 -1;44\
    008 -1;44997 -1;45051 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12366 B14592.50;22704 B14592.112;23565 B14592.67;38142 B14592.91;43826 B14592.68;28338 B1\
      4592.104;32307 B14592.69;38474 B14592.92;43894 B14592.70;28365 B14592.113;32309 B14592.7\
      1;38483 B14592.93;43905 B14592.72;33150 B14592.105;38214 B14592.73;40358 B14592.94;4416\
      7 B14592.74;31339 B14592.110;32399 B14592.75;44811 B14592.95;44838 B14592.76;38320 B1459\
      2.106;38577 B14592.77;44902 B14592.96;44942 B14592.78;38324 B14592.111;38581 B14592.79;4\
      4904 B14592.97;44944 B14592.80;43947 B14592.107;44008 B14592.81;44997 B14592.98;45051 B1\
      4592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-989925) 67108864, degreeTerms% "12372 1;12377 -\
    1;21715 -1;23553 -2;25192 -1;32276 -2;25210 -1;32286 -2;32559 -1;38191 -2;25246 -1;32379 -2;34\
    799 -1;38544 -2;34813 -1;38565 -2;43782 -1;43991 -2;43818 -1;43873 -1;43897 -1;44154 -1;44840 \
    -1;44945 -1;44953 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12377 B14592.50;21715 B14592.51;23553 B14592.52;25192 B14592.53;32276 B14592.54;25210 B14592.5\
    5;32286 B14592.56;32559 B14592.57;38191 B14592.58;25246 B14592.59;32379 B14592.60;34799 B14592\
    .61;38544 B14592.62;34813 B14592.63;38565 B14592.64;43782 B14592.65;43991 B14592.66;23553 B145\
    92.67;43818 B14592.68;32276 B14592.69;43873 B14592.70;32286 B14592.71;43897 B14592.72;38191 B1\
    4592.73;44154 B14592.74;32379 B14592.75;44840 B14592.76;38544 B14592.77;44945 B14592.78;38565 \
    B14592.79;44953 B14592.80;43991 B14592.81;45052 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1067095) 67108864, degreeTerms% "12372 1;12\
    373 -1;22696 -1;23553 -1;28322 -1;32276 -1;28361 -1;32286 -1;33127 -1;38191 -1;31331 -1;32\
    379 -1;38298 -1;38544 -1;38308 -1;38565 -1;43930 -1;43991 -1;38137 -1;43818 -1;38455 -1;43\
    873 -1;38476 -1;43897 -1;40346 -1;44154 -1;44804 -1;44840 -1;44905 -1;44945 -1;44913 -1;44\
    953 -1;44998 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12373 B14592.117;22696 B14592.83;23553 B14592.52;28322 B14592.84;32276 B14592.54;28361 B14592.\
    85;32286 B14592.56;33127 B14592.86;38191 B14592.58;31331 B14592.87;32379 B14592.60;38298 B1459\
    2.88;38544 B14592.62;38308 B14592.89;38565 B14592.64;43930 B14592.90;43991 B14592.66;38137 B14\
    592.114;43818 B14592.68;38455 B14592.92;43873 B14592.70;38476 B14592.93;43897 B14592.72;40346 \
    B14592.94;44154 B14592.74;44804 B14592.115;44840 B14592.76;44905 B14592.96;44945 B14592.78;449\
    13 B14592.97;44953 B14592.80;44998 B14592.98;45052 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1014823) 67108864, degreeTerms% "12372 1;1\
    2376 -1;22116 -1;25192 -1;28322 -2;32276 -2;23632 -1;32559 -1;33127 -2;38191 -2;32091 -1;3\
    4799 -1;38298 -2;38544 -2;43756 -1;43782 -1;43930 -2;43991 -2;38455 -1;43873 -1;40346 -1;4\
    4154 -1;44905 -1;44945 -1;44998 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12376 B14592.50;22116 B14592.100;25192 B14592.53;28322 B14592.84;32276 B14592.54;23632 B1\
      4592.101;32559 B14592.57;33127 B14592.86;38191 B14592.58;32091 B14592.102;34799 B14592.6\
      1;38298 B14592.88;38544 B14592.62;43756 B14592.103;43782 B14592.65;43930 B14592.90;4399\
      1 B14592.66;28322 B14592.104;32276 B14592.69;38455 B14592.92;43873 B14592.70;33127 B1459\
      2.105;38191 B14592.73;40346 B14592.94;44154 B14592.74;38298 B14592.106;38544 B14592.77;4\
      4905 B14592.96;44945 B14592.78;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B1\
      4592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-894875) 67108864, degreeTerms% "12372 1;12375 \
    -1;22134 -1;25210 -1;28361 -2;32286 -2;23632 -1;32559 -1;33127 -2;38191 -2;32125 -1;34813 -1;3\
    8308 -2;38565 -2;43756 -1;43782 -1;43930 -2;43991 -2;38476 -1;43897 -1;40346 -1;44154 -1;4491\
    3 -1;44953 -1;44998 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12375 B14592.50;22134 B14592.116;25210 B14592.55;28361 B14592.85;32286 B14592.56;23632 B1\
      4592.101;32559 B14592.57;33127 B14592.86;38191 B14592.58;32125 B14592.109;34813 B14592.6\
      3;38308 B14592.89;38565 B14592.64;43756 B14592.103;43782 B14592.65;43930 B14592.90;4399\
      1 B14592.66;28361 B14592.113;32286 B14592.71;38476 B14592.93;43897 B14592.72;33127 B1459\
      2.105;38191 B14592.73;40346 B14592.94;44154 B14592.74;38308 B14592.111;38565 B14592.79;4\
      4913 B14592.97;44953 B14592.80;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B1\
      4592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-207913) 8388608, degreeTerms% "12372 1;12374 -\
    1;24286 -1;25246 -1;31331 -2;32379 -2;32091 -1;34799 -1;38298 -2;38544 -2;32125 -1;34813 -1;38\
    308 -2;38565 -2;43756 -1;43782 -1;43930 -2;43991 -2;44804 -1;44840 -1;44905 -1;44945 -1;44913 \
    -1;44953 -1;44998 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12374 B14592.50;24286 B14592.108;25246 B14592.59;31331 B14592.87;32379 B14592.60;32091 B14592.\
    102;34799 B14592.61;38298 B14592.88;38544 B14592.62;32125 B14592.109;34813 B14592.63;38308 B14\
    592.89;38565 B14592.64;43756 B14592.103;43782 B14592.65;43930 B14592.90;43991 B14592.66;31331 \
    B14592.110;32379 B14592.75;44804 B14592.115;44840 B14592.76;38298 B14592.106;38544 B14592.77;4\
    4905 B14592.96;44945 B14592.78;38308 B14592.111;38565 B14592.79;44913 B14592.97;44953 B14592.8\
    0;43930 B14592.107;43991 B14592.81;44998 B14592.98;45052 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12372 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1067095) 67108864, degreeTerms% "12372 1;1\
    2373 -1;22696 -1;23553 -1;38137 -1;43818 -1;28322 -1;32276 -1;38455 -1;43873 -1;28361 -1;3\
    2286 -1;38476 -1;43897 -1;33127 -1;38191 -1;40346 -1;44154 -1;31331 -1;32379 -1;44804 -1;4\
    4840 -1;38298 -1;38544 -1;44905 -1;44945 -1;38308 -1;38565 -1;44913 -1;44953 -1;43930 -1;4\
    3991 -1;44998 -1;45052 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12373 B14592.117;22696 B14592.83;23553 B14592.52;28322 B14592.84;32276 B14592.54;28361 B14592.\
    85;32286 B14592.56;33127 B14592.86;38191 B14592.58;31331 B14592.87;32379 B14592.60;38298 B1459\
    2.88;38544 B14592.62;38308 B14592.89;38565 B14592.64;43930 B14592.90;43991 B14592.66;38137 B14\
    592.114;43818 B14592.68;38455 B14592.92;43873 B14592.70;38476 B14592.93;43897 B14592.72;40346 \
    B14592.94;44154 B14592.74;44804 B14592.115;44840 B14592.76;44905 B14592.96;44945 B14592.78;449\
    13 B14592.97;44953 B14592.80;44998 B14592.98;45052 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2729995) 67108864, degreeTerms% "12378 1;1\
    2382 -1;21716 -1;23554 -2;25194 -2;32277 -4;32562 -1;38192 -2;25247 -1;32380 -2;34801 -2;3\
    8546 -4;43783 -1;43992 -2;43820 -1;43876 -2;44157 -1;44841 -1;44946 -2;45053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12382 B14592.50;21716 B14592.51;23554 B14592.52;25194 B14592.53;32277 B14592.54;25194 B14592.5\
    5;32277 B14592.56;32562 B14592.57;38192 B14592.58;25247 B14592.59;32380 B14592.60;34801 B14592\
    .61;38546 B14592.62;34801 B14592.63;38546 B14592.64;43783 B14592.65;43992 B14592.66;23554 B145\
    92.67;43820 B14592.68;32277 B14592.69;43876 B14592.70;32277 B14592.71;43876 B14592.72;38192 B1\
    4592.73;44157 B14592.74;32380 B14592.75;44841 B14592.76;38546 B14592.77;44946 B14592.78;38546 \
    B14592.79;44946 B14592.80;43992 B14592.81;45053 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (70755) 33554432, degreeTerms% "12378 1;1237\
    9 -1;22697 -1;23554 -1;28328 -2;32277 -2;33130 -1;38192 -1;31332 -1;32380 -1;38299 -2;3854\
    6 -2;43931 -1;43992 -1;38139 -1;43820 -1;38458 -2;43876 -2;40349 -1;44157 -1;44806 -1;4484\
    1 -1;44906 -2;44946 -2;44999 -1;45053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12379 B14592.117;22697 B14592.83;23554 B14592.52;28328 B14592.84;32277 B14592.54;28328 B14592.\
    85;32277 B14592.56;33130 B14592.86;38192 B14592.58;31332 B14592.87;32380 B14592.60;38299 B1459\
    2.88;38546 B14592.62;38299 B14592.89;38546 B14592.64;43931 B14592.90;43992 B14592.66;38139 B14\
    592.114;43820 B14592.68;38458 B14592.92;43876 B14592.70;38458 B14592.93;43876 B14592.72;40349 \
    B14592.94;44157 B14592.74;44806 B14592.115;44841 B14592.76;44906 B14592.96;44946 B14592.78;449\
    06 B14592.97;44946 B14592.80;44999 B14592.98;45053 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14640


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-377149) 67108864, degreeTerms% "12378 1;12381 -\
    1;22119 -1;25194 -1;28328 -2;32277 -2;23634 -1;32562 -1;33130 -2;38192 -2;32097 -1;34801 -1;38\
    299 -2;38546 -2;43757 -1;43783 -1;43931 -2;43992 -2;38458 -1;43876 -1;40349 -1;44157 -1;44906 \
    -1;44946 -1;44999 -1;45053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12381 B14592.99;22119 B14592.100;25194 B14592.53;28328 B14592.84;32277 B14592.54;23634 B1\
      4592.101;32562 B14592.57;33130 B14592.86;38192 B14592.58;32097 B14592.102;34801 B14592.6\
      1;38299 B14592.88;38546 B14592.62;43757 B14592.103;43783 B14592.65;43931 B14592.90;4399\
      2 B14592.66;28328 B14592.104;32277 B14592.69;38458 B14592.92;43876 B14592.70;33130 B1459\
      2.105;38192 B14592.73;40349 B14592.94;44157 B14592.74;38299 B14592.106;38546 B14592.77;4\
      4906 B14592.96;44946 B14592.78;43931 B14592.107;43992 B14592.81;44999 B14592.98;45053 B1\
      4592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-377149) 67108864, degreeTerms% "12378 1;12381 -\
    1;22119 -1;25194 -1;28328 -2;32277 -2;23634 -1;32562 -1;33130 -2;38192 -2;32097 -1;34801 -1;38\
    299 -2;38546 -2;43757 -1;43783 -1;43931 -2;43992 -2;38458 -1;43876 -1;40349 -1;44157 -1;44906 \
    -1;44946 -1;44999 -1;45053 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1685939) 67108864, degreeTerms% "12378 1;12380 \
    -1;24287 -1;25247 -1;31332 -2;32380 -2;32097 -2;34801 -2;38299 -4;38546 -4;43757 -1;43783 -1;4\
    3931 -2;43992 -2;44806 -1;44841 -1;44906 -2;44946 -2;44999 -1;45053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12380 B14592.50;24287 B14592.108;25247 B14592.59;31332 B14592.87;32380 B14592.60;32097 B14592.\
    102;34801 B14592.61;38299 B14592.88;38546 B14592.62;32097 B14592.109;34801 B14592.63;38299 B14\
    592.89;38546 B14592.64;43757 B14592.103;43783 B14592.65;43931 B14592.90;43992 B14592.66;31332 \
    B14592.110;32380 B14592.75;44806 B14592.115;44841 B14592.76;38299 B14592.106;38546 B14592.77;4\
    4906 B14592.96;44946 B14592.78;38299 B14592.111;38546 B14592.79;44906 B14592.97;44946 B14592.8\
    0;43931 B14592.107;43992 B14592.81;44999 B14592.98;45053 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12378 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (70755) 33554432, degreeTerms% "12378 1;1237\
    9 -1;22697 -1;23554 -1;38139 -1;43820 -1;28328 -2;32277 -2;38458 -2;43876 -2;33130 -1;3819\
    2 -1;40349 -1;44157 -1;31332 -1;32380 -1;44806 -1;44841 -1;38299 -2;38546 -2;44906 -2;4494\
    6 -2;43931 -1;43992 -1;44999 -1;45053 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12379 B14592.117;22697 B14592.83;23554 B14592.52;28328 B14592.84;32277 B14592.54;28328 B14592.\
    85;32277 B14592.56;33130 B14592.86;38192 B14592.58;31332 B14592.87;32380 B14592.60;38299 B1459\
    2.88;38546 B14592.62;38299 B14592.89;38546 B14592.64;43931 B14592.90;43992 B14592.66;38139 B14\
    592.114;43820 B14592.68;38458 B14592.92;43876 B14592.70;38458 B14592.93;43876 B14592.72;40349 \
    B14592.94;44157 B14592.74;44806 B14592.115;44841 B14592.76;44906 B14592.96;44946 B14592.78;449\
    06 B14592.97;44946 B14592.80;44999 B14592.98;45053 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-536605) 67108864, degreeTerms% "12383 1;12388 -\
    1;21718 -1;23556 -2;25199 -1;32281 -2;25215 -1;32290 -2;32567 -1;38196 -2;25252 -1;32384 -2;34\
    805 -1;38549 -2;34820 -1;38568 -2;43784 -1;43995 -2;43823 -1;43881 -1;43902 -1;44163 -1;44844 \
    -1;44949 -1;44955 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12388 B14592.50;21718 B14592.51;23556 B14592.52;25199 B14592.53;32281 B14592.54;25215 B14592.5\
    5;32290 B14592.56;32567 B14592.57;38196 B14592.58;25252 B14592.59;32384 B14592.60;34805 B14592\
    .61;38549 B14592.62;34820 B14592.63;38568 B14592.64;43784 B14592.65;43995 B14592.66;23556 B145\
    92.67;43823 B14592.68;32281 B14592.69;43881 B14592.70;32290 B14592.71;43902 B14592.72;38196 B1\
    4592.73;44163 B14592.74;32384 B14592.75;44844 B14592.76;38549 B14592.77;44949 B14592.78;38568 \
    B14592.79;44955 B14592.80;43995 B14592.81;45054 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1200655) 67108864, degreeTerms% "12383 1;12\
    384 -1;22687 -1;23556 -1;28326 -1;32281 -1;28354 -1;32290 -1;33134 -1;38196 -1;31326 -1;32\
    384 -1;38302 -1;38549 -1;38311 -1;38568 -1;43934 -1;43995 -1;38135 -1;43823 -1;38460 -1;43\
    881 -1;38478 -1;43902 -1;40352 -1;44163 -1;44812 -1;44844 -1;44909 -1;44949 -1;44915 -1;44\
    955 -1;45000 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12384 B14592.117;22687 B14592.83;23556 B14592.52;28326 B14592.84;32281 B14592.54;28354 B14592.\
    85;32290 B14592.56;33134 B14592.86;38196 B14592.58;31326 B14592.87;32384 B14592.60;38302 B1459\
    2.88;38549 B14592.62;38311 B14592.89;38568 B14592.64;43934 B14592.90;43995 B14592.66;38135 B14\
    592.91;43823 B14592.68;38460 B14592.92;43881 B14592.70;38478 B14592.93;43902 B14592.72;40352 B\
    14592.94;44163 B14592.74;44812 B14592.115;44844 B14592.76;44909 B14592.96;44949 B14592.78;4491\
    5 B14592.97;44955 B14592.80;45000 B14592.98;45054 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-54525) 4194304, degreeTerms% "12383 1;1238\
    7 -1;22122 -1;25199 -1;28326 -2;32281 -2;23637 -1;32567 -1;33134 -2;38196 -2;32098 -1;3480\
    5 -1;38302 -2;38549 -2;43758 -1;43784 -1;43934 -2;43995 -2;38460 -1;43881 -1;40352 -1;4416\
    3 -1;44909 -1;44949 -1;45000 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12387 B14592.50;22122 B14592.100;25199 B14592.53;28326 B14592.84;32281 B14592.54;23637 B1\
      4592.101;32567 B14592.57;33134 B14592.86;38196 B14592.58;32098 B14592.102;34805 B14592.6\
      1;38302 B14592.88;38549 B14592.62;43758 B14592.103;43784 B14592.65;43934 B14592.90;4399\
      5 B14592.66;28326 B14592.104;32281 B14592.69;38460 B14592.92;43881 B14592.70;33134 B1459\
      2.105;38196 B14592.73;40352 B14592.94;44163 B14592.74;38302 B14592.106;38549 B14592.77;4\
      4909 B14592.96;44949 B14592.78;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B1\
      4592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-749243) 33554432, degreeTerms% "12383 1;12386 -\
    1;22137 -1;25215 -1;28354 -2;32290 -2;23637 -1;32567 -1;33134 -2;38196 -2;32126 -1;34820 -1;38\
    311 -2;38568 -2;43758 -1;43784 -1;43934 -2;43995 -2;38478 -1;43902 -1;40352 -1;44163 -1;44915 \
    -1;44955 -1;45000 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12386 B14592.50;22137 B14592.116;25215 B14592.55;28354 B14592.85;32290 B14592.56;23637 B1\
      4592.101;32567 B14592.57;33134 B14592.86;38196 B14592.58;32126 B14592.109;34820 B14592.6\
      3;38311 B14592.89;38568 B14592.64;43758 B14592.103;43784 B14592.65;43934 B14592.90;4399\
      5 B14592.66;28354 B14592.113;32290 B14592.71;38478 B14592.93;43902 B14592.72;33134 B1459\
      2.105;38196 B14592.73;40352 B14592.94;44163 B14592.74;38311 B14592.111;38568 B14592.79;4\
      4915 B14592.97;44955 B14592.80;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B1\
      4592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-13187) 8388608, degreeTerms% "12383 1;1238\
    5 -1;24288 -1;25252 -1;31326 -2;32384 -2;32098 -1;34805 -1;38302 -2;38549 -2;32126 -1;3482\
    0 -1;38311 -2;38568 -2;43758 -1;43784 -1;43934 -2;43995 -2;44812 -1;44844 -1;44909 -1;4494\
    9 -1;44915 -1;44955 -1;45000 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12385 B14592.50;24288 B14592.108;25252 B14592.59;31326 B14592.87;32384 B14592.60;32098 B14592.\
    102;34805 B14592.61;38302 B14592.88;38549 B14592.62;32126 B14592.109;34820 B14592.63;38311 B14\
    592.89;38568 B14592.64;43758 B14592.103;43784 B14592.65;43934 B14592.90;43995 B14592.66;31326 \
    B14592.110;32384 B14592.75;44812 B14592.115;44844 B14592.76;38302 B14592.106;38549 B14592.77;4\
    4909 B14592.96;44949 B14592.78;38311 B14592.111;38568 B14592.79;44915 B14592.97;44955 B14592.8\
    0;43934 B14592.107;43995 B14592.81;45000 B14592.98;45054 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12383 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1200655) 67108864, degreeTerms% "12383 1;12\
    384 -1;22687 -1;23556 -1;38135 -1;43823 -1;28326 -1;32281 -1;38460 -1;43881 -1;28354 -1;32\
    290 -1;38478 -1;43902 -1;33134 -1;38196 -1;40352 -1;44163 -1;31326 -1;32384 -1;44812 -1;44\
    844 -1;38302 -1;38549 -1;44909 -1;44949 -1;38311 -1;38568 -1;44915 -1;44955 -1;43934 -1;43\
    995 -1;45000 -1;45054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12384 B14592.117;22687 B14592.83;23556 B14592.52;28326 B14592.84;32281 B14592.54;28354 B14592.\
    85;32290 B14592.56;33134 B14592.86;38196 B14592.58;31326 B14592.87;32384 B14592.60;38302 B1459\
    2.88;38549 B14592.62;38311 B14592.89;38568 B14592.64;43934 B14592.90;43995 B14592.66;38135 B14\
    592.91;43823 B14592.68;38460 B14592.92;43881 B14592.70;38478 B14592.93;43902 B14592.72;40352 B\
    14592.94;44163 B14592.74;44812 B14592.115;44844 B14592.76;44909 B14592.96;44949 B14592.78;4491\
    5 B14592.97;44955 B14592.80;45000 B14592.98;45054 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (7381) 1048576, degreeTerms% "12389 1;12394 \
    -1;21719 -1;23557 -2;25196 -1;32282 -2;25212 -1;32291 -2;32553 -1;38197 -2;25253 -1;32388 \
    -2;34803 -1;38552 -2;34816 -1;38571 -2;43785 -1;43999 -2;43814 -1;43864 -1;43867 -1;44149 \
    -1;44847 -1;44951 -1;44957 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12394 B14592.50;21719 B14592.51;23557 B14592.52;25196 B14592.53;32282 B14592.54;25212 B14592.5\
    5;32291 B14592.56;32553 B14592.57;38197 B14592.58;25253 B14592.59;32388 B14592.60;34803 B14592\
    .61;38552 B14592.62;34816 B14592.63;38571 B14592.64;43785 B14592.65;43999 B14592.66;23557 B145\
    92.67;43814 B14592.68;32282 B14592.69;43864 B14592.70;32291 B14592.71;43867 B14592.72;38197 B1\
    4592.73;44149 B14592.74;32388 B14592.75;44847 B14592.76;38552 B14592.77;44951 B14592.78;38571 \
    B14592.79;44957 B14592.80;43999 B14592.81;45055 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-15875) 2097152, degreeTerms% "12389 1;1239\
    0 -1;22699 -1;23557 -1;28313 -1;32282 -1;28319 -1;32291 -1;33120 -1;38197 -1;31337 -1;3238\
    8 -1;38305 -1;38552 -1;38314 -1;38571 -1;43938 -1;43999 -1;38132 -1;43814 -1;38447 -1;4386\
    4 -1;38450 -1;43867 -1;40342 -1;44149 -1;44810 -1;44847 -1;44911 -1;44951 -1;44917 -1;4495\
    7 -1;45001 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12390 B14592.117;22699 B14592.83;23557 B14592.52;28313 B14592.84;32282 B14592.54;28319 B14592.\
    85;32291 B14592.56;33120 B14592.86;38197 B14592.58;31337 B14592.87;32388 B14592.60;38305 B1459\
    2.88;38552 B14592.62;38314 B14592.89;38571 B14592.64;43938 B14592.90;43999 B14592.66;38132 B14\
    592.114;43814 B14592.68;38447 B14592.92;43864 B14592.70;38450 B14592.93;43867 B14592.72;40342 \
    B14592.94;44149 B14592.74;44810 B14592.115;44847 B14592.76;44911 B14592.96;44951 B14592.78;449\
    17 B14592.97;44957 B14592.80;45001 B14592.98;45055 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (2945) 33554432, degreeTerms% "12389 1;1239\
    3 -1;22109 -1;25196 -1;28313 -2;32282 -2;23628 -1;32553 -1;33120 -2;38197 -2;32092 -1;3480\
    3 -1;38305 -2;38552 -2;43759 -1;43785 -1;43938 -2;43999 -2;38447 -1;43864 -1;40342 -1;4414\
    9 -1;44911 -1;44951 -1;45001 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12393 B14592.50;22109 B14592.100;25196 B14592.53;28313 B14592.84;32282 B14592.54;23628 B1\
      4592.101;32553 B14592.57;33120 B14592.86;38197 B14592.58;32092 B14592.102;34803 B14592.6\
      1;38305 B14592.88;38552 B14592.62;43759 B14592.103;43785 B14592.65;43938 B14592.90;4399\
      9 B14592.66;28313 B14592.104;32282 B14592.69;38447 B14592.92;43864 B14592.70;33120 B1459\
      2.105;38197 B14592.73;40342 B14592.94;44149 B14592.74;38305 B14592.106;38552 B14592.77;4\
      4911 B14592.96;44951 B14592.78;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B1\
      4592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-808199) 67108864, degreeTerms% "12389 1;12392 \
    -1;22112 -1;25212 -1;28319 -2;32291 -2;23628 -1;32553 -1;33120 -2;38197 -2;32104 -1;34816 -1;3\
    8314 -2;38571 -2;43759 -1;43785 -1;43938 -2;43999 -2;38450 -1;43867 -1;40342 -1;44149 -1;4491\
    7 -1;44957 -1;45001 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12392 B14592.50;22112 B14592.116;25212 B14592.55;28319 B14592.85;32291 B14592.56;23628 B1\
      4592.101;32553 B14592.57;33120 B14592.86;38197 B14592.58;32104 B14592.109;34816 B14592.6\
      3;38314 B14592.89;38571 B14592.64;43759 B14592.103;43785 B14592.65;43938 B14592.90;4399\
      9 B14592.66;28319 B14592.113;32291 B14592.71;38450 B14592.93;43867 B14592.72;33120 B1459\
      2.105;38197 B14592.73;40342 B14592.94;44149 B14592.74;38314 B14592.111;38571 B14592.79;4\
      4917 B14592.97;44957 B14592.80;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B1\
      4592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-338343) 33554432, degreeTerms% "12389 1;12391 \
    -1;24289 -1;25253 -1;31337 -2;32388 -2;32092 -1;34803 -1;38305 -2;38552 -2;32104 -1;34816 -1;3\
    8314 -2;38571 -2;43759 -1;43785 -1;43938 -2;43999 -2;44810 -1;44847 -1;44911 -1;44951 -1;4491\
    7 -1;44957 -1;45001 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12391 B14592.50;24289 B14592.108;25253 B14592.59;31337 B14592.87;32388 B14592.60;32092 B14592.\
    102;34803 B14592.61;38305 B14592.88;38552 B14592.62;32104 B14592.109;34816 B14592.63;38314 B14\
    592.89;38571 B14592.64;43759 B14592.103;43785 B14592.65;43938 B14592.90;43999 B14592.66;31337 \
    B14592.110;32388 B14592.75;44810 B14592.115;44847 B14592.76;38305 B14592.106;38552 B14592.77;4\
    4911 B14592.96;44951 B14592.78;38314 B14592.111;38571 B14592.79;44917 B14592.97;44957 B14592.8\
    0;43938 B14592.107;43999 B14592.81;45001 B14592.98;45055 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12389 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-15875) 2097152, degreeTerms% "12389 1;1239\
    0 -1;22699 -1;23557 -1;38132 -1;43814 -1;28313 -1;32282 -1;38447 -1;43864 -1;28319 -1;3229\
    1 -1;38450 -1;43867 -1;33120 -1;38197 -1;40342 -1;44149 -1;31337 -1;32388 -1;44810 -1;4484\
    7 -1;38305 -1;38552 -1;44911 -1;44951 -1;38314 -1;38571 -1;44917 -1;44957 -1;43938 -1;4399\
    9 -1;45001 -1;45055 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12390 B14592.117;22699 B14592.83;23557 B14592.52;28313 B14592.84;32282 B14592.54;28319 B14592.\
    85;32291 B14592.56;33120 B14592.86;38197 B14592.58;31337 B14592.87;32388 B14592.60;38305 B1459\
    2.88;38552 B14592.62;38314 B14592.89;38571 B14592.64;43938 B14592.90;43999 B14592.66;38132 B14\
    592.114;43814 B14592.68;38447 B14592.92;43864 B14592.70;38450 B14592.93;43867 B14592.72;40342 \
    B14592.94;44149 B14592.74;44810 B14592.115;44847 B14592.76;44911 B14592.96;44951 B14592.78;449\
    17 B14592.97;44957 B14592.80;45001 B14592.98;45055 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14640
end
end

/- ENReplay.Batches.Degree.B0229 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14656


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-779309) 67108864, degreeTerms% "12395 1;12400 -\
    1;21720 -1;23558 -2;25197 -1;32283 -2;25216 -1;32294 -2;32561 -1;38199 -2;25249 -1;32385 -2;34\
    802 -1;38550 -2;34818 -1;38573 -2;43786 -1;44000 -2;43819 -1;43875 -1;43898 -1;44156 -1;44845 \
    -1;44950 -1;44958 -1;45056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12400 B14592.50;21720 B14592.51;23558 B14592.52;25197 B14592.53;32283 B14592.54;25216 B14592.5\
    5;32294 B14592.56;32561 B14592.57;38199 B14592.58;25249 B14592.59;32385 B14592.60;34802 B14592\
    .61;38550 B14592.62;34818 B14592.63;38573 B14592.64;43786 B14592.65;44000 B14592.66;23558 B145\
    92.67;43819 B14592.68;32283 B14592.69;43875 B14592.70;32294 B14592.71;43898 B14592.72;38199 B1\
    4592.73;44156 B14592.74;32385 B14592.75;44845 B14592.76;38550 B14592.77;44950 B14592.78;38573 \
    B14592.79;44958 B14592.80;44000 B14592.81;45056 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-712629) 67108864, degreeTerms% "12395 1;12396 -\
    1;22700 -1;23558 -1;28323 -1;32283 -1;28362 -1;32294 -1;33129 -1;38199 -1;31334 -1;32385 -1;38\
    303 -1;38550 -1;38316 -1;38573 -1;43939 -1;44000 -1;38138 -1;43819 -1;38457 -1;43875 -1;38477 \
    -1;43898 -1;40348 -1;44156 -1;44807 -1;44845 -1;44910 -1;44950 -1;44918 -1;44958 -1;45002 -1;4\
    5056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12396 B14592.117;22700 B14592.83;23558 B14592.52;28323 B14592.84;32283 B14592.54;28362 B14592.\
    85;32294 B14592.56;33129 B14592.86;38199 B14592.58;31334 B14592.87;32385 B14592.60;38303 B1459\
    2.88;38550 B14592.62;38316 B14592.89;38573 B14592.64;43939 B14592.90;44000 B14592.66;38138 B14\
    592.114;43819 B14592.68;38457 B14592.92;43875 B14592.70;38477 B14592.93;43898 B14592.72;40348 \
    B14592.94;44156 B14592.74;44807 B14592.115;44845 B14592.76;44910 B14592.96;44950 B14592.78;449\
    18 B14592.97;44958 B14592.80;45002 B14592.98;45056 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (169611) 67108864, degreeTerms% "12395 1;1239\
    9 -1;22117 -1;25197 -1;28323 -2;32283 -2;23633 -1;32561 -1;33129 -2;38199 -2;32083 -1;3480\
    2 -1;38303 -2;38550 -2;43760 -1;43786 -1;43939 -2;44000 -2;38457 -1;43875 -1;40348 -1;4415\
    6 -1;44910 -1;44950 -1;45002 -1;45056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12399 B14592.50;22117 B14592.100;25197 B14592.53;28323 B14592.84;32283 B14592.54;23633 B1\
      4592.101;32561 B14592.57;33129 B14592.86;38199 B14592.58;32083 B14592.102;34802 B14592.6\
      1;38303 B14592.88;38550 B14592.62;43760 B14592.103;43786 B14592.65;43939 B14592.90;4400\
      0 B14592.66;28323 B14592.104;32283 B14592.69;38457 B14592.92;43875 B14592.70;33129 B1459\
      2.105;38199 B14592.73;40348 B14592.94;44156 B14592.74;38303 B14592.106;38550 B14592.77;4\
      4910 B14592.96;44950 B14592.78;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B1\
      4592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-403741) 33554432, degreeTerms% "12395 1;12398 -\
    1;22135 -1;25216 -1;28362 -2;32294 -2;23633 -1;32561 -1;33129 -2;38199 -2;32115 -1;34818 -1;38\
    316 -2;38573 -2;43760 -1;43786 -1;43939 -2;44000 -2;38477 -1;43898 -1;40348 -1;44156 -1;44918 \
    -1;44958 -1;45002 -1;45056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12398 B14592.50;22135 B14592.116;25216 B14592.55;28362 B14592.85;32294 B14592.56;23633 B1\
      4592.101;32561 B14592.57;33129 B14592.86;38199 B14592.58;32115 B14592.109;34818 B14592.6\
      3;38316 B14592.89;38573 B14592.64;43760 B14592.103;43786 B14592.65;43939 B14592.90;4400\
      0 B14592.66;28362 B14592.113;32294 B14592.71;38477 B14592.93;43898 B14592.72;33129 B1459\
      2.105;38199 B14592.73;40348 B14592.94;44156 B14592.74;38316 B14592.111;38573 B14592.79;4\
      4918 B14592.97;44958 B14592.80;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B1\
      4592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-204083) 33554432, degreeTerms% "12395 1;12397 -\
    1;24272 -1;25249 -1;31334 -2;32385 -2;32083 -1;34802 -1;38303 -2;38550 -2;32115 -1;34818 -1;38\
    316 -2;38573 -2;43760 -1;43786 -1;43939 -2;44000 -2;44807 -1;44845 -1;44910 -1;44950 -1;44918 \
    -1;44958 -1;45002 -1;45056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12397 B14592.50;24272 B14592.108;25249 B14592.59;31334 B14592.87;32385 B14592.60;32083 B14592.\
    102;34802 B14592.61;38303 B14592.88;38550 B14592.62;32115 B14592.109;34818 B14592.63;38316 B14\
    592.89;38573 B14592.64;43760 B14592.103;43786 B14592.65;43939 B14592.90;44000 B14592.66;31334 \
    B14592.110;32385 B14592.75;44807 B14592.115;44845 B14592.76;38303 B14592.106;38550 B14592.77;4\
    4910 B14592.96;44950 B14592.78;38316 B14592.111;38573 B14592.79;44918 B14592.97;44958 B14592.8\
    0;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-712629) 67108864, degreeTerms% "12395 1;12396 -\
    1;22700 -1;23558 -1;38138 -1;43819 -1;28323 -1;32283 -1;38457 -1;43875 -1;28362 -1;32294 -1;38\
    477 -1;43898 -1;33129 -1;38199 -1;40348 -1;44156 -1;31334 -1;32385 -1;44807 -1;44845 -1;38303 \
    -1;38550 -1;44910 -1;44950 -1;38316 -1;38573 -1;44918 -1;44958 -1;43939 -1;44000 -1;45002 -1;4\
    5056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12396 B14592.117;22700 B14592.83;23558 B14592.52;28323 B14592.84;32283 B14592.54;28362 B14592.\
    85;32294 B14592.56;33129 B14592.86;38199 B14592.58;31334 B14592.87;32385 B14592.60;38303 B1459\
    2.88;38550 B14592.62;38316 B14592.89;38573 B14592.64;43939 B14592.90;44000 B14592.66;38138 B14\
    592.114;43819 B14592.68;38457 B14592.92;43875 B14592.70;38477 B14592.93;43898 B14592.72;40348 \
    B14592.94;44156 B14592.74;44807 B14592.115;44845 B14592.76;44910 B14592.96;44950 B14592.78;449\
    18 B14592.97;44958 B14592.80;45002 B14592.98;45056 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1527747) 67108864, degreeTerms% "12401 1;12406 \
    -1;21721 -1;23559 -2;25200 -1;32285 -2;25213 -1;32292 -2;32564 -1;38201 -2;25250 -1;32386 -2;3\
    4804 -1;38554 -2;34815 -1;38569 -2;43788 -1;44001 -2;43821 -1;43877 -1;43891 -1;44159 -1;4484\
    6 -1;44952 -1;44956 -1;45057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12406 B14592.50;21721 B14592.51;23559 B14592.52;25200 B14592.53;32285 B14592.54;25213 B14592.5\
    5;32292 B14592.56;32564 B14592.57;38201 B14592.58;25250 B14592.59;32386 B14592.60;34804 B14592\
    .61;38554 B14592.62;34815 B14592.63;38569 B14592.64;43788 B14592.65;44001 B14592.66;23559 B145\
    92.67;43821 B14592.68;32285 B14592.69;43877 B14592.70;32292 B14592.71;43891 B14592.72;38201 B1\
    4592.73;44159 B14592.74;32386 B14592.75;44846 B14592.76;38554 B14592.77;44952 B14592.78;38569 \
    B14592.79;44956 B14592.80;44001 B14592.81;45057 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-592547) 67108864, degreeTerms% "12401 1;12402 -\
    1;22701 -1;23559 -1;28329 -1;32285 -1;28336 -1;32292 -1;33132 -1;38201 -1;31335 -1;32386 -1;38\
    307 -1;38554 -1;38312 -1;38569 -1;43940 -1;44001 -1;38140 -1;43821 -1;38459 -1;43877 -1;38471 \
    -1;43891 -1;40351 -1;44159 -1;44809 -1;44846 -1;44912 -1;44952 -1;44916 -1;44956 -1;45003 -1;4\
    5057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12402 B14592.117;22701 B14592.83;23559 B14592.52;28329 B14592.84;32285 B14592.54;28336 B14592.\
    85;32292 B14592.56;33132 B14592.86;38201 B14592.58;31335 B14592.87;32386 B14592.60;38307 B1459\
    2.88;38554 B14592.62;38312 B14592.89;38569 B14592.64;43940 B14592.90;44001 B14592.66;38140 B14\
    592.114;43821 B14592.68;38459 B14592.92;43877 B14592.70;38471 B14592.93;43891 B14592.72;40351 \
    B14592.94;44159 B14592.74;44809 B14592.115;44846 B14592.76;44912 B14592.96;44952 B14592.78;449\
    16 B14592.97;44956 B14592.80;45003 B14592.98;45057 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-756277) 33554432, degreeTerms% "12401 1;12405 -\
    1;22120 -1;25200 -1;28329 -2;32285 -2;23635 -1;32564 -1;33132 -2;38201 -2;32094 -1;34804 -1;38\
    307 -2;38554 -2;43761 -1;43788 -1;43940 -2;44001 -2;38459 -1;43877 -1;40351 -1;44159 -1;44912 \
    -1;44952 -1;45003 -1;45057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12405 B14592.50;22120 B14592.100;25200 B14592.53;28329 B14592.84;32285 B14592.54;23635 B1\
      4592.101;32564 B14592.57;33132 B14592.86;38201 B14592.58;32094 B14592.102;34804 B14592.6\
      1;38307 B14592.88;38554 B14592.62;43761 B14592.103;43788 B14592.65;43940 B14592.90;4400\
      1 B14592.66;28329 B14592.104;32285 B14592.69;38459 B14592.92;43877 B14592.70;33132 B1459\
      2.105;38201 B14592.73;40351 B14592.94;44159 B14592.74;38307 B14592.106;38554 B14592.77;4\
      4912 B14592.96;44952 B14592.78;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B1\
      4592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-49099) 2097152, degreeTerms% "12401 1;1240\
    4 -1;22125 -1;25213 -1;28336 -2;32292 -2;23635 -1;32564 -1;33132 -2;38201 -2;32089 -1;3481\
    5 -1;38312 -2;38569 -2;43761 -1;43788 -1;43940 -2;44001 -2;38471 -1;43891 -1;40351 -1;4415\
    9 -1;44916 -1;44956 -1;45003 -1;45057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12404 B14592.50;22125 B14592.116;25213 B14592.55;28336 B14592.85;32292 B14592.56;23635 B1\
      4592.101;32564 B14592.57;33132 B14592.86;38201 B14592.58;32089 B14592.109;34815 B14592.6\
      3;38312 B14592.89;38569 B14592.64;43761 B14592.103;43788 B14592.65;43940 B14592.90;4400\
      1 B14592.66;28336 B14592.113;32292 B14592.71;38471 B14592.93;43891 B14592.72;33132 B1459\
      2.105;38201 B14592.73;40351 B14592.94;44159 B14592.74;38312 B14592.111;38569 B14592.79;4\
      4916 B14592.97;44956 B14592.80;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B1\
      4592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1364069) 67108864, degreeTerms% "12401 1;1\
    2403 -1;24273 -1;25250 -1;31335 -2;32386 -2;32094 -1;34804 -1;38307 -2;38554 -2;32089 -1;3\
    4815 -1;38312 -2;38569 -2;43761 -1;43788 -1;43940 -2;44001 -2;44809 -1;44846 -1;44912 -1;4\
    4952 -1;44916 -1;44956 -1;45003 -1;45057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12403 B14592.50;24273 B14592.118;25250 B14592.59;31335 B14592.87;32386 B14592.60;32094 B14592.\
    102;34804 B14592.61;38307 B14592.88;38554 B14592.62;32089 B14592.109;34815 B14592.63;38312 B14\
    592.89;38569 B14592.64;43761 B14592.103;43788 B14592.65;43940 B14592.90;44001 B14592.66;31335 \
    B14592.110;32386 B14592.75;44809 B14592.115;44846 B14592.76;38307 B14592.106;38554 B14592.77;4\
    4912 B14592.96;44952 B14592.78;38312 B14592.111;38569 B14592.79;44916 B14592.97;44956 B14592.8\
    0;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-592547) 67108864, degreeTerms% "12401 1;12\
    402 -1;22701 -1;23559 -1;38140 -1;43821 -1;28329 -1;32285 -1;38459 -1;43877 -1;28336 -1;32\
    292 -1;38471 -1;43891 -1;33132 -1;38201 -1;40351 -1;44159 -1;31335 -1;32386 -1;44809 -1;44\
    846 -1;38307 -1;38554 -1;44912 -1;44952 -1;38312 -1;38569 -1;44916 -1;44956 -1;43940 -1;44\
    001 -1;45003 -1;45057 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12402 B14592.117;22701 B14592.83;23559 B14592.52;28329 B14592.84;32285 B14592.54;28336 B14592.\
    85;32292 B14592.56;33132 B14592.86;38201 B14592.58;31335 B14592.87;32386 B14592.60;38307 B1459\
    2.88;38554 B14592.62;38312 B14592.89;38569 B14592.64;43940 B14592.90;44001 B14592.66;38140 B14\
    592.114;43821 B14592.68;38459 B14592.92;43877 B14592.70;38471 B14592.93;43891 B14592.72;40351 \
    B14592.94;44159 B14592.74;44809 B14592.115;44846 B14592.76;44912 B14592.96;44952 B14592.78;449\
    16 B14592.97;44956 B14592.80;45003 B14592.98;45057 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-742625) 67108864, degreeTerms% "12407 1;12411 \
    -1;21726 -1;23566 -2;25235 -2;32316 -4;32586 -1;38220 -2;25267 -1;32407 -2;34833 -2;38589 -4;4\
    3789 -1;44015 -2;43832 -1;43920 -2;44177 -1;44858 -1;44959 -2;45058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12411 B14592.50;21726 B14592.51;23566 B14592.52;25235 B14592.53;32316 B14592.54;25235 B14592.5\
    5;32316 B14592.56;32586 B14592.57;38220 B14592.58;25267 B14592.59;32407 B14592.60;34833 B14592\
    .61;38589 B14592.62;34833 B14592.63;38589 B14592.64;43789 B14592.65;44015 B14592.66;23566 B145\
    92.67;43832 B14592.68;32316 B14592.69;43920 B14592.70;32316 B14592.71;43920 B14592.72;38220 B1\
    4592.73;44177 B14592.74;32407 B14592.75;44858 B14592.76;38589 B14592.77;44959 B14592.78;38589 \
    B14592.79;44959 B14592.80;44015 B14592.81;45058 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-51293) 16777216, degreeTerms% "12407 1;12408 -\
    1;22685 -1;23566 -1;28352 -2;32316 -2;33155 -1;38220 -1;31325 -1;32407 -1;38332 -2;38589 -2;43\
    954 -1;44015 -1;38131 -1;43832 -1;38485 -2;43920 -2;40359 -1;44177 -1;44821 -1;44858 -1;44919 \
    -2;44959 -2;45004 -1;45058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12408 B14592.117;22685 B14592.83;23566 B14592.52;28352 B14592.84;32316 B14592.54;28352 B14592.\
    85;32316 B14592.56;33155 B14592.86;38220 B14592.58;31325 B14592.87;32407 B14592.60;38332 B1459\
    2.88;38589 B14592.62;38332 B14592.89;38589 B14592.64;43954 B14592.90;44015 B14592.66;38131 B14\
    592.91;43832 B14592.68;38485 B14592.92;43920 B14592.70;38485 B14592.93;43920 B14592.72;40359 B\
    14592.94;44177 B14592.74;44821 B14592.95;44858 B14592.76;44919 B14592.96;44959 B14592.78;4491\
    9 B14592.97;44959 B14592.80;45004 B14592.98;45058 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-137693) 8388608, degreeTerms% "12407 1;12410 -\
    1;22144 -1;25235 -1;28352 -2;32316 -2;23647 -1;32586 -1;33155 -2;38220 -2;32127 -1;34833 -1;38\
    332 -2;38589 -2;43763 -1;43789 -1;43954 -2;44015 -2;38485 -1;43920 -1;40359 -1;44177 -1;44919 \
    -1;44959 -1;45004 -1;45058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12410 B14592.99;22144 B14592.100;25235 B14592.53;28352 B14592.84;32316 B14592.54;23647 B1\
      4592.101;32586 B14592.57;33155 B14592.86;38220 B14592.58;32127 B14592.102;34833 B14592.6\
      1;38332 B14592.88;38589 B14592.62;43763 B14592.103;43789 B14592.65;43954 B14592.90;4401\
      5 B14592.66;28352 B14592.104;32316 B14592.69;38485 B14592.92;43920 B14592.70;33155 B1459\
      2.105;38220 B14592.73;40359 B14592.94;44177 B14592.74;38332 B14592.106;38589 B14592.77;4\
      4919 B14592.96;44959 B14592.78;43954 B14592.107;44015 B14592.81;45004 B14592.98;45058 B1\
      4592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-137693) 8388608, degreeTerms% "12407 1;12410 -\
    1;22144 -1;25235 -1;28352 -2;32316 -2;23647 -1;32586 -1;33155 -2;38220 -2;32127 -1;34833 -1;38\
    332 -2;38589 -2;43763 -1;43789 -1;43954 -2;44015 -2;38485 -1;43920 -1;40359 -1;44177 -1;44919 \
    -1;44959 -1;45004 -1;45058 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14672


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-120849) 67108864, degreeTerms% "12407 1;12409 -\
    1;24290 -1;25267 -1;31325 -2;32407 -2;32127 -2;34833 -2;38332 -4;38589 -4;43763 -1;43789 -1;43\
    954 -2;44015 -2;44821 -1;44858 -1;44919 -2;44959 -2;45004 -1;45058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12409 B14592.50;24290 B14592.108;25267 B14592.59;31325 B14592.87;32407 B14592.60;32127 B1\
      4592.102;34833 B14592.61;38332 B14592.88;38589 B14592.62;32127 B14592.109;34833 B14592.6\
      3;38332 B14592.89;38589 B14592.64;43763 B14592.103;43789 B14592.65;43954 B14592.90;4401\
      5 B14592.66;31325 B14592.110;32407 B14592.75;44821 B14592.95;44858 B14592.76;38332 B1459\
      2.106;38589 B14592.77;44919 B14592.96;44959 B14592.78;38332 B14592.111;38589 B14592.79;4\
      4919 B14592.97;44959 B14592.80;43954 B14592.107;44015 B14592.81;45004 B14592.98;45058 B1\
      4592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-51293) 16777216, degreeTerms% "12407 1;1240\
    8 -1;22685 -1;23566 -1;38131 -1;43832 -1;28352 -2;32316 -2;38485 -2;43920 -2;33155 -1;3822\
    0 -1;40359 -1;44177 -1;31325 -1;32407 -1;44821 -1;44858 -1;38332 -2;38589 -2;44919 -2;4495\
    9 -2;43954 -1;44015 -1;45004 -1;45058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12408 B14592.117;22685 B14592.83;23566 B14592.52;28352 B14592.84;32316 B14592.54;28352 B14592.\
    85;32316 B14592.56;33155 B14592.86;38220 B14592.58;31325 B14592.87;32407 B14592.60;38332 B1459\
    2.88;38589 B14592.62;38332 B14592.89;38589 B14592.64;43954 B14592.90;44015 B14592.66;38131 B14\
    592.91;43832 B14592.68;38485 B14592.92;43920 B14592.70;38485 B14592.93;43920 B14592.72;40359 B\
    14592.94;44177 B14592.74;44821 B14592.95;44858 B14592.76;44919 B14592.96;44959 B14592.78;4491\
    9 B14592.97;44959 B14592.80;45004 B14592.98;45058 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-457893) 16777216, degreeTerms% "12412 1;12416 -\
    1;21727 -1;23568 -2;25226 -2;32317 -4;32558 -1;38221 -2;25268 -1;32410 -2;34829 -2;38592 -4;43\
    790 -1;44018 -2;43817 -1;43872 -2;44153 -1;44860 -1;44960 -2;45059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12416 B14592.50;21727 B14592.51;23568 B14592.52;25226 B14592.53;32317 B14592.54;25226 B14592.5\
    5;32317 B14592.56;32558 B14592.57;38221 B14592.58;25268 B14592.59;32410 B14592.60;34829 B14592\
    .61;38592 B14592.62;34829 B14592.63;38592 B14592.64;43790 B14592.65;44018 B14592.66;23568 B145\
    92.67;43817 B14592.68;32317 B14592.69;43872 B14592.70;32317 B14592.71;43872 B14592.72;38221 B1\
    4592.73;44153 B14592.74;32410 B14592.75;44860 B14592.76;38592 B14592.77;44960 B14592.119;3859\
    2 B14592.79;44960 B14592.120;44018 B14592.81;45059 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-930143) 67108864, degreeTerms% "12412 1;12413 -\
    1;22689 -1;23568 -1;28317 -2;32317 -2;33124 -1;38221 -1;31330 -1;32410 -1;38335 -2;38592 -2;43\
    957 -1;44018 -1;38134 -1;43817 -1;38452 -2;43872 -2;40344 -1;44153 -1;44822 -1;44860 -1;44920 \
    -2;44960 -2;45005 -1;45059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12413 B14592.117;22689 B14592.83;23568 B14592.52;28317 B14592.84;32317 B14592.54;28317 B14592.\
    85;32317 B14592.56;33124 B14592.86;38221 B14592.58;31330 B14592.87;32410 B14592.60;38335 B1459\
    2.88;38592 B14592.62;38335 B14592.89;38592 B14592.64;43957 B14592.90;44018 B14592.66;38134 B14\
    592.114;43817 B14592.68;38452 B14592.92;43872 B14592.70;38452 B14592.93;43872 B14592.72;40344 \
    B14592.94;44153 B14592.74;44822 B14592.115;44860 B14592.76;44920 B14592.121;44960 B14592.119;4\
    4920 B14592.122;44960 B14592.120;45005 B14592.98;45059 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-868855) 67108864, degreeTerms% "12412 1;12415 -\
    1;22115 -1;25226 -1;28317 -2;32317 -2;23631 -1;32558 -1;33124 -2;38221 -2;32105 -1;34829 -1;38\
    335 -2;38592 -2;43764 -1;43790 -1;43957 -2;44018 -2;38452 -1;43872 -1;40344 -1;44153 -1;44920 \
    -1;44960 -1;45005 -1;45059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12415 B14592.99;22115 B14592.100;25226 B14592.53;28317 B14592.84;32317 B14592.54;23631 B14592.\
    101;32558 B14592.57;33124 B14592.86;38221 B14592.58;32105 B14592.102;34829 B14592.61;38335 B14\
    592.88;38592 B14592.62;43764 B14592.103;43790 B14592.65;43957 B14592.90;44018 B14592.66;28317 \
    B14592.104;32317 B14592.69;38452 B14592.92;43872 B14592.70;33124 B14592.105;38221 B14592.73;40\
    344 B14592.94;44153 B14592.74;38335 B14592.106;38592 B14592.77;44920 B14592.121;44960 B14592.1\
    19;43957 B14592.107;44018 B14592.81;45005 B14592.98;45059 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-868855) 67108864, degreeTerms% "12412 1;12415 -\
    1;22115 -1;25226 -1;28317 -2;32317 -2;23631 -1;32558 -1;33124 -2;38221 -2;32105 -1;34829 -1;38\
    335 -2;38592 -2;43764 -1;43790 -1;43957 -2;44018 -2;38452 -1;43872 -1;40344 -1;44153 -1;44920 \
    -1;44960 -1;45005 -1;45059 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-193899) 16777216, degreeTerms% "12412 1;12414 -\
    1;24291 -1;25268 -1;31330 -2;32410 -2;32105 -2;34829 -2;38335 -4;38592 -4;43764 -1;43790 -1;43\
    957 -2;44018 -2;44822 -1;44860 -1;44920 -2;44960 -2;45005 -1;45059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12414 B14592.50;24291 B14592.108;25268 B14592.59;31330 B14592.87;32410 B14592.60;32105 B14592.\
    102;34829 B14592.61;38335 B14592.88;38592 B14592.62;32105 B14592.109;34829 B14592.63;38335 B14\
    592.89;38592 B14592.64;43764 B14592.103;43790 B14592.65;43957 B14592.90;44018 B14592.66;31330 \
    B14592.110;32410 B14592.75;44822 B14592.115;44860 B14592.76;38335 B14592.106;38592 B14592.77;4\
    4920 B14592.121;44960 B14592.119;38335 B14592.111;38592 B14592.79;44920 B14592.122;44960 B1459\
    2.120;43957 B14592.107;44018 B14592.81;45005 B14592.98;45059 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-930143) 67108864, degreeTerms% "12412 1;12413 -\
    1;22689 -1;23568 -1;38134 -1;43817 -1;28317 -2;32317 -2;38452 -2;43872 -2;33124 -1;38221 -1;40\
    344 -1;44153 -1;31330 -1;32410 -1;44822 -1;44860 -1;38335 -2;38592 -2;44920 -2;44960 -2;43957 \
    -1;44018 -1;45005 -1;45059 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12413 B14592.117;22689 B14592.83;23568 B14592.52;28317 B14592.84;32317 B14592.54;28317 B14592.\
    85;32317 B14592.56;33124 B14592.86;38221 B14592.58;31330 B14592.87;32410 B14592.60;38335 B1459\
    2.88;38592 B14592.62;38335 B14592.89;38592 B14592.64;43957 B14592.90;44018 B14592.66;38134 B14\
    592.114;43817 B14592.68;38452 B14592.92;43872 B14592.70;38452 B14592.93;43872 B14592.72;40344 \
    B14592.94;44153 B14592.74;44822 B14592.115;44860 B14592.76;44920 B14592.121;44960 B14592.119;4\
    4920 B14592.122;44960 B14592.120;45005 B14592.98;45059 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-276747) 16777216, degreeTerms% "12417 1;12422 -\
    1;21728 -1;23569 -2;25230 -1;32318 -2;25236 -1;32320 -2;32579 -1;38223 -2;25262 -1;32408 -2;34\
    824 -1;38590 -2;34832 -1;38594 -2;43791 -1;44019 -2;43827 -1;43896 -1;43907 -1;44168 -1;44859 \
    -1;44960 -1;44961 -1;45060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12422 B14592.50;21728 B14592.51;23569 B14592.52;25230 B14592.53;32318 B14592.54;25236 B14592.5\
    5;32320 B14592.56;32579 B14592.57;38223 B14592.58;25262 B14592.59;32408 B14592.60;34824 B14592\
    .61;38590 B14592.62;34832 B14592.63;38594 B14592.64;43791 B14592.65;44019 B14592.66;23569 B145\
    92.67;43827 B14592.68;32318 B14592.69;43896 B14592.70;32320 B14592.71;43907 B14592.72;38223 B1\
    4592.73;44168 B14592.74;32408 B14592.75;44859 B14592.76;38590 B14592.77;44960 B14592.78;38594 \
    B14592.79;44961 B14592.80;44019 B14592.81;45060 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-728235) 67108864, degreeTerms% "12417 1;12418 -\
    1;22690 -1;23569 -1;28334 -1;32318 -1;28355 -1;32320 -1;33148 -1;38223 -1;31328 -1;32408 -1;38\
    333 -1;38590 -1;38337 -1;38594 -1;43958 -1;44019 -1;38136 -1;43827 -1;38473 -1;43896 -1;38482 \
    -1;43907 -1;40357 -1;44168 -1;44818 -1;44859 -1;44920 -1;44960 -1;44921 -1;44961 -1;45006 -1;4\
    5060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12418 B14592.117;22690 B14592.83;23569 B14592.52;28334 B14592.84;32318 B14592.54;28355 B14592.\
    85;32320 B14592.56;33148 B14592.86;38223 B14592.58;31328 B14592.87;32408 B14592.60;38333 B1459\
    2.88;38590 B14592.62;38337 B14592.89;38594 B14592.64;43958 B14592.90;44019 B14592.66;38136 B14\
    592.91;43827 B14592.68;38473 B14592.92;43896 B14592.70;38482 B14592.93;43907 B14592.72;40357 B\
    14592.94;44168 B14592.74;44818 B14592.115;44859 B14592.76;44920 B14592.96;44960 B14592.78;4492\
    1 B14592.97;44961 B14592.80;45006 B14592.98;45060 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (155245) 67108864, degreeTerms% "12417 1;12421 -\
    1;22128 -1;25230 -1;28334 -2;32318 -2;23643 -1;32579 -1;33148 -2;38223 -2;32090 -1;34824 -1;38\
    333 -2;38590 -2;43765 -1;43791 -1;43958 -2;44019 -2;38473 -1;43896 -1;40357 -1;44168 -1;44920 \
    -1;44960 -1;45006 -1;45060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12421 B14592.50;22128 B14592.100;25230 B14592.53;28334 B14592.84;32318 B14592.54;23643 B1\
      4592.101;32579 B14592.57;33148 B14592.86;38223 B14592.58;32090 B14592.102;34824 B14592.6\
      1;38333 B14592.88;38590 B14592.62;43765 B14592.103;43791 B14592.65;43958 B14592.90;4401\
      9 B14592.66;28334 B14592.104;32318 B14592.69;38473 B14592.92;43896 B14592.70;33148 B1459\
      2.105;38223 B14592.73;40357 B14592.94;44168 B14592.74;38333 B14592.106;38590 B14592.77;4\
      4920 B14592.96;44960 B14592.78;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B1\
      4592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (38397) 67108864, degreeTerms% "12417 1;1242\
    0 -1;22140 -1;25236 -1;28355 -2;32320 -2;23643 -1;32579 -1;33148 -2;38223 -2;32116 -1;3483\
    2 -1;38337 -2;38594 -2;43765 -1;43791 -1;43958 -2;44019 -2;38482 -1;43907 -1;40357 -1;4416\
    8 -1;44921 -1;44961 -1;45006 -1;45060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12420 B14592.50;22140 B14592.116;25236 B14592.55;28355 B14592.85;32320 B14592.56;23643 B1\
      4592.101;32579 B14592.57;33148 B14592.86;38223 B14592.58;32116 B14592.109;34832 B14592.6\
      3;38337 B14592.89;38594 B14592.64;43765 B14592.103;43791 B14592.65;43958 B14592.90;4401\
      9 B14592.66;28355 B14592.113;32320 B14592.71;38482 B14592.93;43907 B14592.72;33148 B1459\
      2.105;38223 B14592.73;40357 B14592.94;44168 B14592.74;38337 B14592.111;38594 B14592.79;4\
      4921 B14592.97;44961 B14592.80;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B1\
      4592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (14149) 33554432, degreeTerms% "12417 1;1241\
    9 -1;24274 -1;25262 -1;31328 -2;32408 -2;32090 -1;34824 -1;38333 -2;38590 -2;32116 -1;3483\
    2 -1;38337 -2;38594 -2;43765 -1;43791 -1;43958 -2;44019 -2;44818 -1;44859 -1;44920 -1;4496\
    0 -1;44921 -1;44961 -1;45006 -1;45060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12419 B14592.50;24274 B14592.108;25262 B14592.59;31328 B14592.87;32408 B14592.60;32090 B14592.\
    102;34824 B14592.61;38333 B14592.88;38590 B14592.62;32116 B14592.109;34832 B14592.63;38337 B14\
    592.89;38594 B14592.64;43765 B14592.103;43791 B14592.65;43958 B14592.90;44019 B14592.66;31328 \
    B14592.110;32408 B14592.75;44818 B14592.115;44859 B14592.76;38333 B14592.106;38590 B14592.77;4\
    4920 B14592.96;44960 B14592.78;38337 B14592.111;38594 B14592.79;44921 B14592.97;44961 B14592.8\
    0;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-728235) 67108864, degreeTerms% "12417 1;12\
    418 -1;22690 -1;23569 -1;38136 -1;43827 -1;28334 -1;32318 -1;38473 -1;43896 -1;28355 -1;32\
    320 -1;38482 -1;43907 -1;33148 -1;38223 -1;40357 -1;44168 -1;31328 -1;32408 -1;44818 -1;44\
    859 -1;38333 -1;38590 -1;44920 -1;44960 -1;38337 -1;38594 -1;44921 -1;44961 -1;43958 -1;44\
    019 -1;45006 -1;45060 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12418 B14592.117;22690 B14592.83;23569 B14592.52;28334 B14592.84;32318 B14592.54;28355 B14592.\
    85;32320 B14592.56;33148 B14592.86;38223 B14592.58;31328 B14592.87;32408 B14592.60;38333 B1459\
    2.88;38590 B14592.62;38337 B14592.89;38594 B14592.64;43958 B14592.90;44019 B14592.66;38136 B14\
    592.91;43827 B14592.68;38473 B14592.92;43896 B14592.70;38482 B14592.93;43907 B14592.72;40357 B\
    14592.94;44168 B14592.74;44818 B14592.115;44859 B14592.76;44920 B14592.96;44960 B14592.78;4492\
    1 B14592.97;44961 B14592.80;45006 B14592.98;45060 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-406255) 33554432, degreeTerms% "12423 1;12427 \
    -1;21729 -1;23570 -2;25223 -2;32321 -4;32552 -1;38224 -2;25269 -1;32417 -2;34825 -2;38604 -4;4\
    3792 -1;44029 -2;43813 -1;43863 -2;44148 -1;44864 -1;44962 -2;45061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12427 B14592.50;21729 B14592.51;23570 B14592.52;25223 B14592.53;32321 B14592.54;25223 B14592.5\
    5;32321 B14592.56;32552 B14592.57;38224 B14592.58;25269 B14592.59;32417 B14592.60;34825 B14592\
    .61;38604 B14592.62;34825 B14592.63;38604 B14592.64;43792 B14592.65;44029 B14592.66;23570 B145\
    92.67;43813 B14592.68;32321 B14592.69;43863 B14592.70;32321 B14592.71;43863 B14592.72;38224 B1\
    4592.73;44148 B14592.74;32417 B14592.75;44864 B14592.76;38604 B14592.77;44962 B14592.119;3860\
    4 B14592.79;44962 B14592.120;44029 B14592.81;45061 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-80035) 8388608, degreeTerms% "12423 1;1242\
    4 -1;22705 -1;23570 -1;28312 -2;32321 -2;33119 -1;38224 -1;31348 -1;32417 -1;38347 -2;3860\
    4 -2;43968 -1;44029 -1;38131 -1;43813 -1;38446 -2;43863 -2;40341 -1;44148 -1;44821 -1;4486\
    4 -1;44922 -2;44962 -2;45007 -1;45061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12424 B14592.117;22705 B14592.83;23570 B14592.52;28312 B14592.84;32321 B14592.54;28312 B14592.\
    85;32321 B14592.56;33119 B14592.86;38224 B14592.58;31348 B14592.87;32417 B14592.60;38347 B1459\
    2.88;38604 B14592.62;38347 B14592.89;38604 B14592.64;43968 B14592.90;44029 B14592.66;38131 B14\
    592.114;43813 B14592.68;38446 B14592.92;43863 B14592.70;38446 B14592.93;43863 B14592.72;40341 \
    B14592.94;44148 B14592.74;44821 B14592.115;44864 B14592.76;44922 B14592.121;44962 B14592.119;4\
    4922 B14592.122;44962 B14592.120;45007 B14592.98;45061 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14688


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-253297) 16777216, degreeTerms% "12423 1;12426 -\
    1;22108 -1;25223 -1;28312 -2;32321 -2;23627 -1;32552 -1;33119 -2;38224 -2;32099 -1;34825 -1;38\
    347 -2;38604 -2;43767 -1;43792 -1;43968 -2;44029 -2;38446 -1;43863 -1;40341 -1;44148 -1;44922 \
    -1;44962 -1;45007 -1;45061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12426 B14592.99;22108 B14592.100;25223 B14592.53;28312 B14592.84;32321 B14592.54;23627 B14592.\
    101;32552 B14592.57;33119 B14592.86;38224 B14592.58;32099 B14592.102;34825 B14592.61;38347 B14\
    592.88;38604 B14592.62;43767 B14592.103;43792 B14592.65;43968 B14592.90;44029 B14592.66;28312 \
    B14592.104;32321 B14592.69;38446 B14592.92;43863 B14592.70;33119 B14592.105;38224 B14592.73;40\
    341 B14592.94;44148 B14592.74;38347 B14592.106;38604 B14592.77;44922 B14592.121;44962 B14592.1\
    19;43968 B14592.107;44029 B14592.81;45007 B14592.98;45061 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-253297) 16777216, degreeTerms% "12423 1;12426 -\
    1;22108 -1;25223 -1;28312 -2;32321 -2;23627 -1;32552 -1;33119 -2;38224 -2;32099 -1;34825 -1;38\
    347 -2;38604 -2;43767 -1;43792 -1;43968 -2;44029 -2;38446 -1;43863 -1;40341 -1;44148 -1;44922 \
    -1;44962 -1;45007 -1;45061 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1087459) 67108864, degreeTerms% "12423 1;12425 \
    -1;24292 -1;25269 -1;31348 -2;32417 -2;32099 -2;34825 -2;38347 -4;38604 -4;43767 -1;43792 -1;4\
    3968 -2;44029 -2;44821 -1;44864 -1;44922 -2;44962 -2;45007 -1;45061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12425 B14592.50;24292 B14592.108;25269 B14592.59;31348 B14592.87;32417 B14592.60;32099 B14592.\
    102;34825 B14592.61;38347 B14592.88;38604 B14592.62;32099 B14592.109;34825 B14592.63;38347 B14\
    592.89;38604 B14592.64;43767 B14592.103;43792 B14592.65;43968 B14592.90;44029 B14592.66;31348 \
    B14592.110;32417 B14592.75;44821 B14592.115;44864 B14592.76;38347 B14592.106;38604 B14592.77;4\
    4922 B14592.121;44962 B14592.119;38347 B14592.111;38604 B14592.79;44922 B14592.122;44962 B1459\
    2.120;43968 B14592.107;44029 B14592.81;45007 B14592.98;45061 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-80035) 8388608, degreeTerms% "12423 1;1242\
    4 -1;22705 -1;23570 -1;38131 -1;43813 -1;28312 -2;32321 -2;38446 -2;43863 -2;33119 -1;3822\
    4 -1;40341 -1;44148 -1;31348 -1;32417 -1;44821 -1;44864 -1;38347 -2;38604 -2;44922 -2;4496\
    2 -2;43968 -1;44029 -1;45007 -1;45061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12424 B14592.117;22705 B14592.83;23570 B14592.52;28312 B14592.84;32321 B14592.54;28312 B14592.\
    85;32321 B14592.56;33119 B14592.86;38224 B14592.58;31348 B14592.87;32417 B14592.60;38347 B1459\
    2.88;38604 B14592.62;38347 B14592.89;38604 B14592.64;43968 B14592.90;44029 B14592.66;38131 B14\
    592.114;43813 B14592.68;38446 B14592.92;43863 B14592.70;38446 B14592.93;43863 B14592.72;40341 \
    B14592.94;44148 B14592.74;44821 B14592.115;44864 B14592.76;44922 B14592.121;44962 B14592.119;4\
    4922 B14592.122;44962 B14592.120;45007 B14592.98;45061 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1547971) 67108864, degreeTerms% "12428 1;12433 \
    -1;21730 -1;23571 -2;25224 -1;32322 -2;25227 -1;32324 -2;32555 -1;38226 -2;25263 -1;32414 -2;3\
    4822 -1;38597 -2;34827 -1;38606 -2;43794 -1;44030 -2;43815 -1;43866 -1;43868 -1;44150 -1;4486\
    3 -1;44963 -1;44964 -1;45062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12433 B14592.50;21730 B14592.51;23571 B14592.52;25224 B14592.53;32322 B14592.54;25227 B14592.5\
    5;32324 B14592.56;32555 B14592.57;38226 B14592.58;25263 B14592.59;32414 B14592.60;34822 B14592\
    .61;38597 B14592.62;34827 B14592.63;38606 B14592.64;43794 B14592.65;44030 B14592.66;23571 B145\
    92.67;43815 B14592.68;32322 B14592.69;43866 B14592.70;32324 B14592.71;43868 B14592.72;38226 B1\
    4592.73;44150 B14592.74;32414 B14592.75;44863 B14592.76;38597 B14592.77;44963 B14592.78;38606 \
    B14592.79;44964 B14592.120;44030 B14592.81;45062 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-556363) 67108864, degreeTerms% "12428 1;12429 -\
    1;22706 -1;23571 -1;28314 -1;32322 -1;28320 -1;32324 -1;33122 -1;38226 -1;31345 -1;32414 -1;38\
    340 -1;38597 -1;38349 -1;38606 -1;43969 -1;44030 -1;38133 -1;43815 -1;38449 -1;43866 -1;38451 \
    -1;43868 -1;40343 -1;44150 -1;44816 -1;44863 -1;44923 -1;44963 -1;44924 -1;44964 -1;45008 -1;4\
    5062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12429 B14592.117;22706 B14592.83;23571 B14592.52;28314 B14592.84;32322 B14592.54;28320 B14592.\
    85;32324 B14592.56;33122 B14592.86;38226 B14592.58;31345 B14592.87;32414 B14592.60;38340 B1459\
    2.88;38597 B14592.62;38349 B14592.89;38606 B14592.64;43969 B14592.90;44030 B14592.66;38133 B14\
    592.114;43815 B14592.68;38449 B14592.92;43866 B14592.70;38451 B14592.93;43868 B14592.72;40343 \
    B14592.94;44150 B14592.74;44816 B14592.115;44863 B14592.76;44923 B14592.96;44963 B14592.78;449\
    24 B14592.122;44964 B14592.120;45008 B14592.98;45062 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-602047) 67108864, degreeTerms% "12428 1;12432 -\
    1;22110 -1;25224 -1;28314 -2;32322 -2;23629 -1;32555 -1;33122 -2;38226 -2;32084 -1;34822 -1;38\
    340 -2;38597 -2;43768 -1;43794 -1;43969 -2;44030 -2;38449 -1;43866 -1;40343 -1;44150 -1;44923 \
    -1;44963 -1;45008 -1;45062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12432 B14592.50;22110 B14592.100;25224 B14592.53;28314 B14592.84;32322 B14592.54;23629 B1\
      4592.101;32555 B14592.57;33122 B14592.86;38226 B14592.58;32084 B14592.102;34822 B14592.6\
      1;38340 B14592.88;38597 B14592.62;43768 B14592.103;43794 B14592.65;43969 B14592.90;4403\
      0 B14592.66;28314 B14592.104;32322 B14592.69;38449 B14592.92;43866 B14592.70;33122 B1459\
      2.105;38226 B14592.73;40343 B14592.94;44150 B14592.74;38340 B14592.106;38597 B14592.77;4\
      4923 B14592.96;44963 B14592.78;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B1\
      4592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-788853) 67108864, degreeTerms% "12428 1;12431 -\
    1;22113 -1;25227 -1;28320 -2;32324 -2;23629 -1;32555 -1;33122 -2;38226 -2;32101 -1;34827 -1;38\
    349 -2;38606 -2;43768 -1;43794 -1;43969 -2;44030 -2;38451 -1;43868 -1;40343 -1;44150 -1;44924 \
    -1;44964 -1;45008 -1;45062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12431 B14592.50;22113 B14592.116;25227 B14592.55;28320 B14592.85;32324 B14592.56;23629 B14592.\
    101;32555 B14592.57;33122 B14592.86;38226 B14592.58;32101 B14592.109;34827 B14592.63;38349 B14\
    592.89;38606 B14592.64;43768 B14592.103;43794 B14592.65;43969 B14592.90;44030 B14592.66;28320 \
    B14592.113;32324 B14592.71;38451 B14592.93;43868 B14592.72;33122 B14592.105;38226 B14592.73;40\
    343 B14592.94;44150 B14592.74;38349 B14592.111;38606 B14592.79;44924 B14592.122;44964 B14592.1\
    20;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1124453) 67108864, degreeTerms% "12428 1;12430 \
    -1;24275 -1;25263 -1;31345 -2;32414 -2;32084 -1;34822 -1;38340 -2;38597 -2;32101 -1;34827 -1;3\
    8349 -2;38606 -2;43768 -1;43794 -1;43969 -2;44030 -2;44816 -1;44863 -1;44923 -1;44963 -1;4492\
    4 -1;44964 -1;45008 -1;45062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12430 B14592.50;24275 B14592.108;25263 B14592.59;31345 B14592.87;32414 B14592.60;32084 B14592.\
    102;34822 B14592.61;38340 B14592.88;38597 B14592.62;32101 B14592.109;34827 B14592.63;38349 B14\
    592.89;38606 B14592.64;43768 B14592.103;43794 B14592.65;43969 B14592.90;44030 B14592.66;31345 \
    B14592.110;32414 B14592.75;44816 B14592.115;44863 B14592.76;38340 B14592.106;38597 B14592.77;4\
    4923 B14592.96;44963 B14592.78;38349 B14592.111;38606 B14592.79;44924 B14592.122;44964 B14592.\
    120;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-556363) 67108864, degreeTerms% "12428 1;12429 -\
    1;22706 -1;23571 -1;38133 -1;43815 -1;28314 -1;32322 -1;38449 -1;43866 -1;28320 -1;32324 -1;38\
    451 -1;43868 -1;33122 -1;38226 -1;40343 -1;44150 -1;31345 -1;32414 -1;44816 -1;44863 -1;38340 \
    -1;38597 -1;44923 -1;44963 -1;38349 -1;38606 -1;44924 -1;44964 -1;43969 -1;44030 -1;45008 -1;4\
    5062 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12429 B14592.117;22706 B14592.83;23571 B14592.52;28314 B14592.84;32322 B14592.54;28320 B14592.\
    85;32324 B14592.56;33122 B14592.86;38226 B14592.58;31345 B14592.87;32414 B14592.60;38340 B1459\
    2.88;38597 B14592.62;38349 B14592.89;38606 B14592.64;43969 B14592.90;44030 B14592.66;38133 B14\
    592.114;43815 B14592.68;38449 B14592.92;43866 B14592.70;38451 B14592.93;43868 B14592.72;40343 \
    B14592.94;44150 B14592.74;44816 B14592.115;44863 B14592.76;44923 B14592.96;44963 B14592.78;449\
    24 B14592.122;44964 B14592.120;45008 B14592.98;45062 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-185721) 33554432, degreeTerms% "12434 1;12439 \
    -1;21731 -1;23572 -2;25228 -1;32325 -2;25237 -1;32330 -2;32575 -1;38231 -2;25259 -1;32411 -2;3\
    4821 -1;38595 -2;34830 -1;38609 -2;43796 -1;44031 -2;43824 -1;43890 -1;43903 -1;44164 -1;4486\
    1 -1;44962 -1;44965 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12439 B14592.50;21731 B14592.51;23572 B14592.52;25228 B14592.53;32325 B14592.54;25237 B14592.5\
    5;32330 B14592.56;32575 B14592.57;38231 B14592.58;25259 B14592.59;32411 B14592.60;34821 B14592\
    .61;38595 B14592.62;34830 B14592.63;38609 B14592.64;43796 B14592.65;44031 B14592.66;23572 B145\
    92.67;43824 B14592.68;32325 B14592.69;43890 B14592.70;32330 B14592.71;43903 B14592.72;38231 B1\
    4592.73;44164 B14592.74;32411 B14592.75;44861 B14592.76;38595 B14592.77;44962 B14592.78;38609 \
    B14592.79;44965 B14592.80;44031 B14592.81;45063 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1705707) 67108864, degreeTerms% "12434 1;1\
    2435 -1;22707 -1;23572 -1;28331 -1;32325 -1;28364 -1;32330 -1;33145 -1;38231 -1;31342 -1;3\
    2411 -1;38338 -1;38595 -1;38352 -1;38609 -1;43970 -1;44031 -1;38143 -1;43824 -1;38470 -1;4\
    3890 -1;38481 -1;43903 -1;40355 -1;44164 -1;44813 -1;44861 -1;44922 -1;44962 -1;44925 -1;4\
    4965 -1;45009 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12435 B14592.117;22707 B14592.83;23572 B14592.52;28331 B14592.84;32325 B14592.54;28364 B14592.\
    85;32330 B14592.56;33145 B14592.86;38231 B14592.58;31342 B14592.87;32411 B14592.60;38338 B1459\
    2.88;38595 B14592.62;38352 B14592.89;38609 B14592.64;43970 B14592.90;44031 B14592.66;38143 B14\
    592.114;43824 B14592.68;38470 B14592.92;43890 B14592.70;38481 B14592.93;43903 B14592.72;40355 \
    B14592.94;44164 B14592.74;44813 B14592.115;44861 B14592.76;44922 B14592.96;44962 B14592.78;449\
    25 B14592.97;44965 B14592.80;45009 B14592.98;45063 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1543) 131072, degreeTerms% "12434 1;12438 \
    -1;22123 -1;25228 -1;28331 -2;32325 -2;23638 -1;32575 -1;33145 -2;38231 -2;32082 -1;34821 \
    -1;38338 -2;38595 -2;43770 -1;43796 -1;43970 -2;44031 -2;38470 -1;43890 -1;40355 -1;44164 \
    -1;44922 -1;44962 -1;45009 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12438 B14592.50;22123 B14592.100;25228 B14592.53;28331 B14592.84;32325 B14592.54;23638 B1\
      4592.101;32575 B14592.57;33145 B14592.86;38231 B14592.58;32082 B14592.102;34821 B14592.6\
      1;38338 B14592.88;38595 B14592.62;43770 B14592.103;43796 B14592.65;43970 B14592.90;4403\
      1 B14592.66;28331 B14592.104;32325 B14592.69;38470 B14592.92;43890 B14592.70;33145 B1459\
      2.105;38231 B14592.73;40355 B14592.94;44164 B14592.74;38338 B14592.106;38595 B14592.77;4\
      4922 B14592.96;44962 B14592.78;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B1\
      4592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1484811) 67108864, degreeTerms% "12434 1;1\
    2437 -1;22138 -1;25237 -1;28364 -2;32330 -2;23638 -1;32575 -1;33145 -2;38231 -2;32112 -1;3\
    4830 -1;38352 -2;38609 -2;43770 -1;43796 -1;43970 -2;44031 -2;38481 -1;43903 -1;40355 -1;4\
    4164 -1;44925 -1;44965 -1;45009 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12437 B14592.50;22138 B14592.116;25237 B14592.55;28364 B14592.85;32330 B14592.56;23638 B1\
      4592.101;32575 B14592.57;33145 B14592.86;38231 B14592.58;32112 B14592.109;34830 B14592.6\
      3;38352 B14592.89;38609 B14592.64;43770 B14592.103;43796 B14592.65;43970 B14592.90;4403\
      1 B14592.66;28364 B14592.113;32330 B14592.71;38481 B14592.93;43903 B14592.72;33145 B1459\
      2.105;38231 B14592.73;40355 B14592.94;44164 B14592.74;38352 B14592.111;38609 B14592.79;4\
      4925 B14592.97;44965 B14592.80;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B1\
      4592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-102511) 16777216, degreeTerms% "12434 1;12436 \
    -1;24268 -1;25259 -1;31342 -2;32411 -2;32082 -1;34821 -1;38338 -2;38595 -2;32112 -1;34830 -1;3\
    8352 -2;38609 -2;43770 -1;43796 -1;43970 -2;44031 -2;44813 -1;44861 -1;44922 -1;44962 -1;4492\
    5 -1;44965 -1;45009 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12436 B14592.50;24268 B14592.108;25259 B14592.59;31342 B14592.87;32411 B14592.60;32082 B14592.\
    102;34821 B14592.61;38338 B14592.88;38595 B14592.62;32112 B14592.109;34830 B14592.63;38352 B14\
    592.89;38609 B14592.64;43770 B14592.103;43796 B14592.65;43970 B14592.90;44031 B14592.66;31342 \
    B14592.110;32411 B14592.75;44813 B14592.115;44861 B14592.76;38338 B14592.106;38595 B14592.77;4\
    4922 B14592.96;44962 B14592.78;38352 B14592.111;38609 B14592.79;44925 B14592.97;44965 B14592.8\
    0;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1705707) 67108864, degreeTerms% "12434 1;1\
    2435 -1;22707 -1;23572 -1;38143 -1;43824 -1;28331 -1;32325 -1;38470 -1;43890 -1;28364 -1;3\
    2330 -1;38481 -1;43903 -1;33145 -1;38231 -1;40355 -1;44164 -1;31342 -1;32411 -1;44813 -1;4\
    4861 -1;38338 -1;38595 -1;44922 -1;44962 -1;38352 -1;38609 -1;44925 -1;44965 -1;43970 -1;4\
    4031 -1;45009 -1;45063 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12435 B14592.117;22707 B14592.83;23572 B14592.52;28331 B14592.84;32325 B14592.54;28364 B14592.\
    85;32330 B14592.56;33145 B14592.86;38231 B14592.58;31342 B14592.87;32411 B14592.60;38338 B1459\
    2.88;38595 B14592.62;38352 B14592.89;38609 B14592.64;43970 B14592.90;44031 B14592.66;38143 B14\
    592.114;43824 B14592.68;38470 B14592.92;43890 B14592.70;38481 B14592.93;43903 B14592.72;40355 \
    B14592.94;44164 B14592.74;44813 B14592.115;44861 B14592.76;44922 B14592.96;44962 B14592.78;449\
    25 B14592.97;44965 B14592.80;45009 B14592.98;45063 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14704


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-831883) 67108864, degreeTerms% "12440 1;12444 -\
    1;21732 -1;23573 -2;25231 -2;32327 -4;32576 -1;38232 -2;25260 -1;32412 -2;34823 -2;38599 -4;43\
    797 -1;44032 -2;43825 -1;43892 -2;44165 -1;44862 -1;44964 -2;45064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12444 B14592.50;21732 B14592.51;23573 B14592.52;25231 B14592.53;32327 B14592.54;25231 B14592.5\
    5;32327 B14592.56;32576 B14592.57;38232 B14592.58;25260 B14592.59;32412 B14592.60;34823 B14592\
    .61;38599 B14592.62;34823 B14592.63;38599 B14592.64;43797 B14592.65;44032 B14592.66;23573 B145\
    92.67;43825 B14592.68;32327 B14592.69;43892 B14592.70;32327 B14592.71;43892 B14592.72;38232 B1\
    4592.73;44165 B14592.74;32412 B14592.75;44862 B14592.76;38599 B14592.77;44964 B14592.78;38599 \
    B14592.79;44964 B14592.80;44032 B14592.81;45064 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-323335) 33554432, degreeTerms% "12440 1;12441 -\
    1;22708 -1;23573 -1;28337 -2;32327 -2;33146 -1;38232 -1;31343 -1;32412 -1;38342 -2;38599 -2;43\
    971 -1;44032 -1;38144 -1;43825 -1;38472 -2;43892 -2;40356 -1;44165 -1;44815 -1;44862 -1;44924 \
    -2;44964 -2;45010 -1;45064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12441 B14592.117;22708 B14592.83;23573 B14592.52;28337 B14592.84;32327 B14592.54;28337 B14592.\
    85;32327 B14592.56;33146 B14592.86;38232 B14592.58;31343 B14592.87;32412 B14592.60;38342 B1459\
    2.88;38599 B14592.62;38342 B14592.89;38599 B14592.64;43971 B14592.90;44032 B14592.66;38144 B14\
    592.114;43825 B14592.68;38472 B14592.92;43892 B14592.70;38472 B14592.93;43892 B14592.72;40356 \
    B14592.94;44165 B14592.74;44815 B14592.115;44862 B14592.76;44924 B14592.96;44964 B14592.78;449\
    24 B14592.97;44964 B14592.80;45010 B14592.98;45064 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1164895) 67108864, degreeTerms% "12440 1;12443 \
    -1;22126 -1;25231 -1;28337 -2;32327 -2;23640 -1;32576 -1;33146 -2;38232 -2;32086 -1;34823 -1;3\
    8342 -2;38599 -2;43772 -1;43797 -1;43971 -2;44032 -2;38472 -1;43892 -1;40356 -1;44165 -1;4492\
    4 -1;44964 -1;45010 -1;45064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12443 B14592.99;22126 B14592.100;25231 B14592.53;28337 B14592.84;32327 B14592.54;23640 B1\
      4592.101;32576 B14592.57;33146 B14592.86;38232 B14592.58;32086 B14592.102;34823 B14592.6\
      1;38342 B14592.88;38599 B14592.62;43772 B14592.103;43797 B14592.65;43971 B14592.90;4403\
      2 B14592.66;28337 B14592.104;32327 B14592.69;38472 B14592.92;43892 B14592.70;33146 B1459\
      2.105;38232 B14592.73;40356 B14592.94;44165 B14592.74;38342 B14592.106;38599 B14592.77;4\
      4924 B14592.96;44964 B14592.78;43971 B14592.107;44032 B14592.81;45010 B14592.98;45064 B1\
      4592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1164895) 67108864, degreeTerms% "12440 1;12443 \
    -1;22126 -1;25231 -1;28337 -2;32327 -2;23640 -1;32576 -1;33146 -2;38232 -2;32086 -1;34823 -1;3\
    8342 -2;38599 -2;43772 -1;43797 -1;43971 -2;44032 -2;38472 -1;43892 -1;40356 -1;44165 -1;4492\
    4 -1;44964 -1;45010 -1;45064 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-408327) 16777216, degreeTerms% "12440 1;12442 -\
    1;24269 -1;25260 -1;31343 -2;32412 -2;32086 -2;34823 -2;38342 -4;38599 -4;43772 -1;43797 -1;43\
    971 -2;44032 -2;44815 -1;44862 -1;44924 -2;44964 -2;45010 -1;45064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12442 B14592.50;24269 B14592.108;25260 B14592.59;31343 B14592.87;32412 B14592.60;32086 B14592.\
    102;34823 B14592.61;38342 B14592.88;38599 B14592.62;32086 B14592.109;34823 B14592.63;38342 B14\
    592.89;38599 B14592.64;43772 B14592.103;43797 B14592.65;43971 B14592.90;44032 B14592.66;31343 \
    B14592.110;32412 B14592.75;44815 B14592.115;44862 B14592.76;38342 B14592.106;38599 B14592.77;4\
    4924 B14592.96;44964 B14592.78;38342 B14592.111;38599 B14592.79;44924 B14592.97;44964 B14592.8\
    0;43971 B14592.107;44032 B14592.81;45010 B14592.98;45064 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-323335) 33554432, degreeTerms% "12440 1;12441 -\
    1;22708 -1;23573 -1;38144 -1;43825 -1;28337 -2;32327 -2;38472 -2;43892 -2;33146 -1;38232 -1;40\
    356 -1;44165 -1;31343 -1;32412 -1;44815 -1;44862 -1;38342 -2;38599 -2;44924 -2;44964 -2;43971 \
    -1;44032 -1;45010 -1;45064 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12441 B14592.117;22708 B14592.83;23573 B14592.52;28337 B14592.84;32327 B14592.54;28337 B14592.\
    85;32327 B14592.56;33146 B14592.86;38232 B14592.58;31343 B14592.87;32412 B14592.60;38342 B1459\
    2.88;38599 B14592.62;38342 B14592.89;38599 B14592.64;43971 B14592.90;44032 B14592.66;38144 B14\
    592.114;43825 B14592.68;38472 B14592.92;43892 B14592.70;38472 B14592.93;43892 B14592.72;40356 \
    B14592.94;44165 B14592.74;44815 B14592.115;44862 B14592.76;44924 B14592.96;44964 B14592.78;449\
    24 B14592.97;44964 B14592.80;45010 B14592.98;45064 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1685731) 67108864, degreeTerms% "12445 1;12449 \
    -1;21733 -1;23590 -1;25278 -3;32466 -3;34842 -3;38661 -3;43798 -1;44106 -1;23601 -1;44795 -1;3\
    2502 -3;44874 -3;38698 -3;45020 -3;44130 -1;45089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12449 B14592.123;21733 B14592.124;23590 B14592.125;25278 B14592.126;32466 B14592.127;25278 B14\
    592.128;32466 B14592.129;34842 B14592.130;38661 B14592.131;25278 B14592.132;32466 B14592.133;3\
    4842 B14592.134;38661 B14592.135;34842 B14592.136;38661 B14592.137;43798 B14592.138;44106 B145\
    92.139;23601 B14592.140;44795 B14592.141;32502 B14592.142;44874 B14592.143;32502 B14592.144;44\
    874 B14592.145;38698 B14592.146;45020 B14592.147;32502 B14592.148;44874 B14592.149;38698 B1459\
    2.150;45020 B14592.151;38698 B14592.152;45020 B14592.153;44130 B14592.154;45089 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (629845) 33554432, degreeTerms% "12445 1;1244\
    8 -1;23217 -1;23590 -1;31650 -3;32466 -3;38395 -3;38661 -3;44050 -1;44106 -1;43818 -1;4479\
    5 -1;44840 -3;44874 -3;44966 -3;45020 -3;45065 -1;45089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12448 B14592.123;23217 B14592.156;23590 B14592.125;31650 B14592.157;32466 B14592.127;31650 B14\
    592.158;32466 B14592.129;38395 B14592.159;38661 B14592.131;31650 B14592.160;32466 B14592.133;3\
    8395 B14592.161;38661 B14592.135;38395 B14592.162;38661 B14592.137;44050 B14592.163;44106 B145\
    92.139;43818 B14592.164;44795 B14592.141;44840 B14592.165;44874 B14592.143;44840 B14592.166;44\
    874 B14592.145;44966 B14592.167;45020 B14592.147;44840 B14592.168;44874 B14592.149;44966 B1459\
    2.169;45020 B14592.151;44966 B14592.170;45020 B14592.153;45065 B14592.171;45089 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;1244\
    7 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;4379\
    8 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;4502\
    0 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12447 B14592.172;24313 B14592.173;25278 B14592.126;31650 B14592.157;32466 B14592.127;32580 B14\
    592.174;34842 B14592.130;38395 B14592.159;38661 B14592.131;32580 B14592.175;34842 B14592.134;3\
    8395 B14592.161;38661 B14592.135;43776 B14592.176;43798 B14592.138;44050 B14592.163;44106 B145\
    92.139;31687 B14592.177;32502 B14592.142;44840 B14592.165;44874 B14592.143;38422 B14592.178;38\
    698 B14592.146;44966 B14592.167;45020 B14592.147;38422 B14592.179;38698 B14592.150;44966 B1459\
    2.169;45020 B14592.151;44066 B14592.180;44130 B14592.154;45065 B14592.171;45089 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;1244\
    7 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;4379\
    8 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;4502\
    0 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;1244\
    7 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;4379\
    8 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;4502\
    0 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-432125) 67108864, degreeTerms% "12445 1;12446 \
    -1;23237 -1;23601 -1;43818 -1;44795 -1;31687 -3;32502 -3;44840 -3;44874 -3;38422 -3;38698 -3;4\
    4966 -3;45020 -3;44066 -1;44130 -1;45065 -1;45089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12446 B14592.123;23237 B14592.181;23601 B14592.140;43818 B14592.164;44795 B14592.141;31687 B14\
    592.177;32502 B14592.142;44840 B14592.165;44874 B14592.143;31687 B14592.182;32502 B14592.144;4\
    4840 B14592.166;44874 B14592.145;38422 B14592.178;38698 B14592.146;44966 B14592.167;45020 B145\
    92.147;31687 B14592.183;32502 B14592.148;44840 B14592.168;44874 B14592.149;38422 B14592.179;38\
    698 B14592.150;44966 B14592.169;45020 B14592.151;38422 B14592.184;38698 B14592.152;44966 B1459\
    2.170;45020 B14592.153;44066 B14592.180;44130 B14592.154;45065 B14592.171;45089 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-531791) 33554432, degreeTerms% "12450 1;12455 \
    -1;21734 -1;23591 -1;25271 -1;32467 -1;25279 -2;32468 -2;34836 -2;38662 -2;34844 -1;38664 -1;4\
    3799 -1;44108 -1;23597 -1;44797 -1;32479 -1;44868 -1;32488 -2;44875 -2;38675 -2;45021 -2;3869\
    2 -1;45022 -1;44123 -1;45090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12455 B14592.123;21734 B14592.124;23591 B14592.125;25271 B14592.126;32467 B14592.127;25279 B14\
    592.128;32468 B14592.129;34836 B14592.130;38662 B14592.131;25279 B14592.132;32468 B14592.133;3\
    4836 B14592.134;38662 B14592.135;34844 B14592.136;38664 B14592.137;43799 B14592.138;44108 B145\
    92.139;23597 B14592.140;44797 B14592.141;32479 B14592.142;44868 B14592.185;32488 B14592.144;44\
    875 B14592.186;38675 B14592.146;45021 B14592.147;32488 B14592.148;44875 B14592.187;38675 B1459\
    2.150;45021 B14592.151;38692 B14592.152;45022 B14592.153;44123 B14592.154;45090 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-273341) 16777216, degreeTerms% "12450 1;12454 \
    -1;23220 -1;23591 -1;31653 -1;32467 -1;31654 -2;32468 -2;38396 -2;38662 -2;38397 -1;38664 -1;4\
    4051 -1;44108 -1;43822 -1;44797 -1;44825 -1;44868 -1;44832 -2;44875 -2;44967 -2;45021 -2;4496\
    8 -1;45022 -1;45066 -1;45090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12454 B14592.123;23220 B14592.156;23591 B14592.125;31653 B14592.157;32467 B14592.127;31654 B14\
    592.158;32468 B14592.129;38396 B14592.159;38662 B14592.131;31654 B14592.160;32468 B14592.133;3\
    8396 B14592.161;38662 B14592.135;38397 B14592.162;38664 B14592.137;44051 B14592.163;44108 B145\
    92.139;43822 B14592.164;44797 B14592.141;44825 B14592.165;44868 B14592.185;44832 B14592.166;44\
    875 B14592.186;44967 B14592.167;45021 B14592.147;44832 B14592.168;44875 B14592.187;44967 B1459\
    2.169;45021 B14592.151;44968 B14592.170;45022 B14592.153;45066 B14592.171;45090 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-296509) 67108864, degreeTerms% "12450 1;12453 \
    -1;24296 -1;25271 -1;31653 -1;32467 -1;32565 -2;34836 -2;38396 -2;38662 -2;43777 -1;43799 -1;4\
    4051 -1;44108 -1;31676 -1;32479 -1;44825 -1;44868 -1;38407 -2;38675 -2;44967 -2;45021 -2;4405\
    9 -1;44123 -1;45066 -1;45090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12453 B14592.123;24296 B14592.173;25271 B14592.126;31653 B14592.157;32467 B14592.127;32565 B14\
    592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32565 B14592.175;34836 B14592.134;3\
    8396 B14592.161;38662 B14592.135;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B145\
    92.139;31676 B14592.177;32479 B14592.142;44825 B14592.165;44868 B14592.185;38407 B14592.178;38\
    675 B14592.146;44967 B14592.167;45021 B14592.147;38407 B14592.179;38675 B14592.150;44967 B1459\
    2.169;45021 B14592.151;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-160555) 67108864, degreeTerms% "12450 1;12\
    452 -1;24314 -1;25279 -1;31654 -1;32468 -1;32565 -1;34836 -1;38396 -1;38662 -1;32582 -1;34\
    844 -1;38397 -1;38664 -1;43777 -1;43799 -1;44051 -1;44108 -1;31682 -1;32488 -1;44832 -1;44\
    875 -1;38407 -1;38675 -1;44967 -1;45021 -1;38416 -1;38692 -1;44968 -1;45022 -1;44059 -1;44\
    123 -1;45066 -1;45090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12452 B14592.188;24314 B14592.189;25279 B14592.128;31654 B14592.158;32468 B14592.129;32565 B14\
    592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32582 B14592.190;34844 B14592.136;3\
    8397 B14592.162;38664 B14592.137;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B145\
    92.139;31682 B14592.182;32488 B14592.144;44832 B14592.166;44875 B14592.186;38407 B14592.178;38\
    675 B14592.146;44967 B14592.167;45021 B14592.147;38416 B14592.184;38692 B14592.152;44968 B1459\
    2.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14704
end
end

/- ENReplay.Batches.Degree.B0230 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14720


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-160555) 67108864, degreeTerms% "12450 1;12452 -\
    1;24314 -1;25279 -1;31654 -1;32468 -1;32565 -1;34836 -1;38396 -1;38662 -1;32582 -1;34844 -1;38\
    397 -1;38664 -1;43777 -1;43799 -1;44051 -1;44108 -1;31682 -1;32488 -1;44832 -1;44875 -1;38407 \
    -1;38675 -1;44967 -1;45021 -1;38416 -1;38692 -1;44968 -1;45022 -1;44059 -1;44123 -1;45066 -1;4\
    5090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12452 B14592.188;24314 B14592.189;25279 B14592.128;31654 B14592.158;32468 B14592.129;32565 B14\
    592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32582 B14592.190;34844 B14592.136;3\
    8397 B14592.162;38664 B14592.137;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B145\
    92.139;31682 B14592.182;32488 B14592.144;44832 B14592.166;44875 B14592.186;38407 B14592.178;38\
    675 B14592.146;44967 B14592.167;45021 B14592.147;38416 B14592.184;38692 B14592.152;44968 B1459\
    2.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-157629) 8388608, degreeTerms% "12450 1;1245\
    1 -1;23234 -1;23597 -1;43822 -1;44797 -1;31676 -1;32479 -1;44825 -1;44868 -1;31682 -2;3248\
    8 -2;44832 -2;44875 -2;38407 -2;38675 -2;44967 -2;45021 -2;38416 -1;38692 -1;44968 -1;4502\
    2 -1;44059 -1;44123 -1;45066 -1;45090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12451 B14592.123;23234 B14592.181;23597 B14592.140;43822 B14592.164;44797 B14592.141;31676 B14\
    592.177;32479 B14592.142;44825 B14592.165;44868 B14592.185;31682 B14592.182;32488 B14592.144;4\
    4832 B14592.166;44875 B14592.186;38407 B14592.178;38675 B14592.146;44967 B14592.167;45021 B145\
    92.147;31682 B14592.183;32488 B14592.148;44832 B14592.168;44875 B14592.187;38407 B14592.179;38\
    675 B14592.150;44967 B14592.169;45021 B14592.151;38416 B14592.184;38692 B14592.152;44968 B1459\
    2.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1217663) 67108864, degreeTerms% "12456 1;12459 \
    -1;21735 -1;23592 -2;25280 -3;32470 -6;34843 -3;38665 -6;43800 -1;44109 -2;44796 -1;44876 -3;4\
    5023 -3;45091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12459 B14592.123;21735 B14592.124;23592 B14592.125;25280 B14592.126;32470 B14592.127;25280 B14\
    592.128;32470 B14592.129;34843 B14592.130;38665 B14592.131;25280 B14592.132;32470 B14592.133;3\
    4843 B14592.134;38665 B14592.135;34843 B14592.136;38665 B14592.137;43800 B14592.138;44109 B145\
    92.139;23592 B14592.140;44796 B14592.141;32470 B14592.142;44876 B14592.143;32470 B14592.144;44\
    876 B14592.145;38665 B14592.146;45023 B14592.147;32470 B14592.148;44876 B14592.149;38665 B1459\
    2.150;45023 B14592.151;38665 B14592.152;45023 B14592.153;44109 B14592.154;45091 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5101) 1048576, degreeTerms% "12456 1;12457 -1;2\
    3221 -1;23592 -1;31655 -3;32470 -3;38398 -3;38665 -3;44052 -1;44109 -1;43820 -1;44796 -1;4484\
    1 -3;44876 -3;44969 -3;45023 -3;45067 -1;45091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12457 B14592.191;23221 B14592.156;23592 B14592.125;31655 B14592.157;32470 B14592.127;31655 B14\
    592.158;32470 B14592.129;38398 B14592.159;38665 B14592.131;31655 B14592.160;32470 B14592.133;3\
    8398 B14592.161;38665 B14592.135;38398 B14592.162;38665 B14592.137;44052 B14592.163;44109 B145\
    92.139;43820 B14592.164;44796 B14592.141;44841 B14592.165;44876 B14592.143;44841 B14592.166;44\
    876 B14592.145;44969 B14592.167;45023 B14592.147;44841 B14592.168;44876 B14592.149;44969 B1459\
    2.169;45023 B14592.151;44969 B14592.170;45023 B14592.153;45067 B14592.171;45091 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;\
    24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;4405\
    2 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12458 B14592.172;24315 B14592.173;25280 B14592.126;31655 B14592.157;32470 B14592.127;32581 B14\
    592.174;34843 B14592.130;38398 B14592.159;38665 B14592.131;32581 B14592.175;34843 B14592.134;3\
    8398 B14592.161;38665 B14592.135;43778 B14592.176;43800 B14592.138;44052 B14592.163;44109 B145\
    92.139;31655 B14592.177;32470 B14592.142;44841 B14592.165;44876 B14592.143;38398 B14592.178;38\
    665 B14592.146;44969 B14592.167;45023 B14592.147;38398 B14592.179;38665 B14592.150;44969 B1459\
    2.169;45023 B14592.151;44052 B14592.180;44109 B14592.154;45067 B14592.171;45091 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;\
    24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;4405\
    2 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (70769) 67108864, degreeTerms% "12456 1;12458 -1;\
    24315 -1;25280 -1;31655 -2;32470 -2;32581 -2;34843 -2;38398 -4;38665 -4;43778 -1;43800 -1;4405\
    2 -2;44109 -2;44841 -1;44876 -1;44969 -2;45023 -2;45067 -1;45091 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12456 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5101) 1048576, degreeTerms% "12456 1;12457 -1;2\
    3221 -1;23592 -1;43820 -1;44796 -1;31655 -3;32470 -3;44841 -3;44876 -3;38398 -3;38665 -3;4496\
    9 -3;45023 -3;44052 -1;44109 -1;45067 -1;45091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12457 B14592.191;23221 B14592.156;23592 B14592.125;31655 B14592.157;32470 B14592.127;31655 B14\
    592.158;32470 B14592.129;38398 B14592.159;38665 B14592.131;31655 B14592.160;32470 B14592.133;3\
    8398 B14592.161;38665 B14592.135;38398 B14592.162;38665 B14592.137;44052 B14592.163;44109 B145\
    92.139;43820 B14592.164;44796 B14592.141;44841 B14592.165;44876 B14592.143;44841 B14592.166;44\
    876 B14592.145;44969 B14592.167;45023 B14592.147;44841 B14592.168;44876 B14592.149;44969 B1459\
    2.169;45023 B14592.151;44969 B14592.170;45023 B14592.153;45067 B14592.171;45091 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-399561) 33554432, degreeTerms% "12460 1;12464 -\
    1;21737 -1;23593 -1;25284 -3;32472 -3;34847 -3;38667 -3;43801 -1;44111 -1;23603 -1;44798 -1;32\
    504 -3;44880 -3;38700 -3;45027 -3;44132 -1;45095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12464 B14592.123;21737 B14592.124;23593 B14592.125;25284 B14592.126;32472 B14592.127;25284 B14\
    592.128;32472 B14592.129;34847 B14592.130;38667 B14592.131;25284 B14592.132;32472 B14592.133;3\
    4847 B14592.134;38667 B14592.135;34847 B14592.136;38667 B14592.137;43801 B14592.138;44111 B145\
    92.139;23603 B14592.140;44798 B14592.141;32504 B14592.142;44880 B14592.143;32504 B14592.144;44\
    880 B14592.145;38700 B14592.146;45027 B14592.147;32504 B14592.148;44880 B14592.149;38700 B1459\
    2.150;45027 B14592.151;38700 B14592.152;45027 B14592.153;44132 B14592.154;45095 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-252891) 33554432, degreeTerms% "12460 1;12463 -\
    1;23218 -1;23593 -1;31652 -3;32472 -3;38400 -3;38667 -3;44054 -1;44111 -1;43814 -1;44798 -1;44\
    847 -3;44880 -3;44973 -3;45027 -3;45071 -1;45095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12463 B14592.123;23218 B14592.156;23593 B14592.125;31652 B14592.157;32472 B14592.127;31652 B14\
    592.158;32472 B14592.129;38400 B14592.159;38667 B14592.131;31652 B14592.160;32472 B14592.133;3\
    8400 B14592.161;38667 B14592.135;38400 B14592.162;38667 B14592.137;44054 B14592.163;44111 B145\
    92.139;43814 B14592.164;44798 B14592.141;44847 B14592.165;44880 B14592.143;44847 B14592.166;44\
    880 B14592.145;44973 B14592.167;45027 B14592.147;44847 B14592.168;44880 B14592.149;44973 B1459\
    2.169;45027 B14592.151;44973 B14592.170;45027 B14592.153;45071 B14592.171;45095 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -\
    1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44\
    054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 \
    -1;44132 -1;45071 -1;45095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12462 B14592.172;24316 B14592.173;25284 B14592.126;31652 B14592.157;32472 B14592.127;32583 B14\
    592.174;34847 B14592.130;38400 B14592.159;38667 B14592.131;32583 B14592.175;34847 B14592.134;3\
    8400 B14592.161;38667 B14592.135;43779 B14592.176;43801 B14592.138;44054 B14592.163;44111 B145\
    92.139;31670 B14592.177;32504 B14592.142;44847 B14592.165;44880 B14592.143;38424 B14592.178;38\
    700 B14592.146;44973 B14592.167;45027 B14592.147;38424 B14592.179;38700 B14592.150;44973 B1459\
    2.169;45027 B14592.151;44068 B14592.180;44132 B14592.154;45071 B14592.171;45095 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -\
    1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44\
    054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 \
    -1;44132 -1;45071 -1;45095 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-56843) 33554432, degreeTerms% "12460 1;12462 -\
    1;24316 -1;25284 -1;31652 -1;32472 -1;32583 -2;34847 -2;38400 -2;38667 -2;43779 -1;43801 -1;44\
    054 -1;44111 -1;31670 -1;32504 -1;44847 -1;44880 -1;38424 -2;38700 -2;44973 -2;45027 -2;44068 \
    -1;44132 -1;45071 -1;45095 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12460 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-184749) 16777216, degreeTerms% "12460 1;12461 \
    -1;23226 -1;23603 -1;43814 -1;44798 -1;31670 -3;32504 -3;44847 -3;44880 -3;38424 -3;38700 -3;4\
    4973 -3;45027 -3;44068 -1;44132 -1;45071 -1;45095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12461 B14592.123;23226 B14592.181;23603 B14592.140;43814 B14592.164;44798 B14592.141;31670 B14\
    592.177;32504 B14592.142;44847 B14592.165;44880 B14592.143;31670 B14592.182;32504 B14592.144;4\
    4847 B14592.166;44880 B14592.145;38424 B14592.178;38700 B14592.146;44973 B14592.167;45027 B145\
    92.147;31670 B14592.183;32504 B14592.148;44847 B14592.168;44880 B14592.149;38424 B14592.179;38\
    700 B14592.150;44973 B14592.169;45027 B14592.151;38424 B14592.184;38700 B14592.152;44973 B1459\
    2.170;45027 B14592.153;44068 B14592.180;44132 B14592.154;45071 B14592.171;45095 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-365381) 33554432, degreeTerms% "12465 1;12470 \
    -1;21738 -1;23594 -1;25282 -2;32473 -2;34845 -1;38668 -1;25285 -1;32475 -1;34846 -2;38670 -2;4\
    3802 -1;44113 -1;23605 -1;44800 -1;32505 -2;44881 -2;38701 -1;45028 -1;32507 -1;44882 -1;3870\
    3 -2;45029 -2;44134 -1;45096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12470 B14592.123;21738 B14592.124;23594 B14592.125;25282 B14592.126;32473 B14592.127;25282 B14\
    592.128;32473 B14592.129;34845 B14592.130;38668 B14592.131;25285 B14592.132;32475 B14592.133;3\
    4846 B14592.134;38670 B14592.135;34846 B14592.136;38670 B14592.137;43802 B14592.138;44113 B145\
    92.139;23605 B14592.140;44800 B14592.141;32505 B14592.142;44881 B14592.143;32505 B14592.144;44\
    881 B14592.145;38701 B14592.146;45028 B14592.147;32507 B14592.148;44882 B14592.149;38703 B1459\
    2.150;45029 B14592.151;38703 B14592.152;45029 B14592.153;44134 B14592.154;45096 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-945547) 67108864, degreeTerms% "12465 1;12469 \
    -1;23222 -1;23594 -1;31656 -2;32473 -2;38401 -1;38668 -1;31658 -1;32475 -1;38403 -2;38670 -2;4\
    4056 -1;44113 -1;43823 -1;44800 -1;44842 -2;44881 -2;44974 -1;45028 -1;44844 -1;44882 -1;4497\
    5 -2;45029 -2;45072 -1;45096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12469 B14592.123;23222 B14592.156;23594 B14592.125;31656 B14592.157;32473 B14592.127;31656 B14\
    592.158;32473 B14592.129;38401 B14592.159;38668 B14592.131;31658 B14592.160;32475 B14592.133;3\
    8403 B14592.161;38670 B14592.135;38403 B14592.162;38670 B14592.137;44056 B14592.163;44113 B145\
    92.139;43823 B14592.164;44800 B14592.141;44842 B14592.165;44881 B14592.143;44842 B14592.166;44\
    881 B14592.145;44974 B14592.167;45028 B14592.147;44844 B14592.168;44882 B14592.149;44975 B1459\
    2.169;45029 B14592.151;44975 B14592.170;45029 B14592.153;45072 B14592.171;45096 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14736


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-360379) 67108864, degreeTerms% "12465 1;12468 -\
    1;24303 -1;25282 -1;31656 -1;32473 -1;32556 -1;34845 -1;38401 -1;38668 -1;32572 -1;34846 -1;38\
    403 -1;38670 -1;43780 -1;43802 -1;44056 -1;44113 -1;31688 -1;32505 -1;44842 -1;44881 -1;38425 \
    -1;38701 -1;44974 -1;45028 -1;38427 -1;38703 -1;44975 -1;45029 -1;44070 -1;44134 -1;45072 -1;4\
    5096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12468 B14592.192;24303 B14592.173;25282 B14592.126;31656 B14592.157;32473 B14592.127;32556 B14\
    592.174;34845 B14592.130;38401 B14592.159;38668 B14592.131;32572 B14592.175;34846 B14592.134;3\
    8403 B14592.161;38670 B14592.135;43780 B14592.176;43802 B14592.138;44056 B14592.163;44113 B145\
    92.139;31688 B14592.177;32505 B14592.142;44842 B14592.165;44881 B14592.143;38425 B14592.178;38\
    701 B14592.146;44974 B14592.167;45028 B14592.147;38427 B14592.179;38703 B14592.150;44975 B1459\
    2.169;45029 B14592.151;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-360379) 67108864, degreeTerms% "12465 1;12468 -\
    1;24303 -1;25282 -1;31656 -1;32473 -1;32556 -1;34845 -1;38401 -1;38668 -1;32572 -1;34846 -1;38\
    403 -1;38670 -1;43780 -1;43802 -1;44056 -1;44113 -1;31688 -1;32505 -1;44842 -1;44881 -1;38425 \
    -1;38701 -1;44974 -1;45028 -1;38427 -1;38703 -1;44975 -1;45029 -1;44070 -1;44134 -1;45072 -1;4\
    5096 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-686331) 67108864, degreeTerms% "12465 1;12467 -\
    1;24317 -1;25285 -1;31658 -1;32475 -1;32572 -2;34846 -2;38403 -2;38670 -2;43780 -1;43802 -1;44\
    056 -1;44113 -1;31690 -1;32507 -1;44844 -1;44882 -1;38427 -2;38703 -2;44975 -2;45029 -2;44070 \
    -1;44134 -1;45072 -1;45096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12467 B14592.123;24317 B14592.193;25285 B14592.132;31658 B14592.160;32475 B14592.133;32572 B14\
    592.175;34846 B14592.134;38403 B14592.161;38670 B14592.135;32572 B14592.190;34846 B14592.136;3\
    8403 B14592.162;38670 B14592.137;43780 B14592.176;43802 B14592.138;44056 B14592.163;44113 B145\
    92.139;31690 B14592.183;32507 B14592.148;44844 B14592.168;44882 B14592.149;38427 B14592.179;38\
    703 B14592.150;44975 B14592.169;45029 B14592.151;38427 B14592.184;38703 B14592.152;44975 B1459\
    2.170;45029 B14592.153;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12465 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-391547) 67108864, degreeTerms% "12465 1;12466 -\
    1;23238 -1;23605 -1;43823 -1;44800 -1;31688 -2;32505 -2;44842 -2;44881 -2;38425 -1;38701 -1;44\
    974 -1;45028 -1;31690 -1;32507 -1;44844 -1;44882 -1;38427 -2;38703 -2;44975 -2;45029 -2;44070 \
    -1;44134 -1;45072 -1;45096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12466 B14592.123;23238 B14592.181;23605 B14592.140;43823 B14592.164;44800 B14592.141;31688 B14\
    592.177;32505 B14592.142;44842 B14592.165;44881 B14592.143;31688 B14592.182;32505 B14592.144;4\
    4842 B14592.166;44881 B14592.145;38425 B14592.178;38701 B14592.146;44974 B14592.167;45028 B145\
    92.147;31690 B14592.183;32507 B14592.148;44844 B14592.168;44882 B14592.149;38427 B14592.179;38\
    703 B14592.150;44975 B14592.169;45029 B14592.151;38427 B14592.184;38703 B14592.152;44975 B1459\
    2.170;45029 B14592.153;44070 B14592.180;44134 B14592.154;45072 B14592.171;45096 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-981487) 33554432, degreeTerms% "12471 1;12475 -\
    1;21739 -1;23595 -2;25270 -1;32476 -2;25286 -2;32485 -4;34834 -2;38671 -4;34848 -1;38691 -2;43\
    803 -1;44121 -2;44795 -1;44865 -1;44874 -2;45030 -2;45040 -1;45097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12475 B14592.123;21739 B14592.124;23595 B14592.125;25270 B14592.126;32476 B14592.127;25286 B14\
    592.128;32485 B14592.129;34834 B14592.130;38671 B14592.131;25286 B14592.132;32485 B14592.133;3\
    4834 B14592.134;38671 B14592.135;34848 B14592.136;38691 B14592.137;43803 B14592.138;44121 B145\
    92.139;23595 B14592.140;44795 B14592.194;32476 B14592.142;44865 B14592.185;32485 B14592.144;44\
    874 B14592.186;38671 B14592.146;45030 B14592.147;32485 B14592.148;44874 B14592.187;38671 B1459\
    2.150;45030 B14592.151;38691 B14592.152;45040 B14592.153;44121 B14592.154;45097 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1074817) 67108864, degreeTerms% "12471 1;12472 \
    -1;23232 -1;23595 -1;31674 -1;32476 -1;31680 -2;32485 -2;38404 -2;38671 -2;38415 -1;38691 -1;4\
    4057 -1;44121 -1;43828 -1;44795 -1;44823 -1;44865 -1;44831 -2;44874 -2;44976 -2;45030 -2;4498\
    6 -1;45040 -1;45073 -1;45097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12472 B14592.191;23232 B14592.156;23595 B14592.125;31674 B14592.157;32476 B14592.127;31680 B14\
    592.158;32485 B14592.129;38404 B14592.159;38671 B14592.131;31680 B14592.160;32485 B14592.133;3\
    8404 B14592.161;38671 B14592.135;38415 B14592.162;38691 B14592.137;44057 B14592.163;44121 B145\
    92.139;43828 B14592.164;44795 B14592.194;44823 B14592.165;44865 B14592.185;44831 B14592.166;44\
    874 B14592.186;44976 B14592.167;45030 B14592.147;44831 B14592.168;44874 B14592.187;44976 B1459\
    2.169;45030 B14592.151;44986 B14592.170;45040 B14592.153;45073 B14592.171;45097 B14592.155"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-767253) 67108864, degreeTerms% "12471 1;12474 -\
    1;24293 -1;25270 -1;31674 -2;32476 -2;32559 -2;34834 -2;38404 -4;38671 -4;43782 -1;43803 -1;44\
    057 -2;44121 -2;44823 -1;44865 -1;44976 -2;45030 -2;45073 -1;45097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12474 B14592.123;24293 B14592.173;25270 B14592.126;31674 B14592.157;32476 B14592.127;32559 B14\
    592.174;34834 B14592.130;38404 B14592.159;38671 B14592.131;32559 B14592.175;34834 B14592.134;3\
    8404 B14592.161;38671 B14592.135;43782 B14592.176;43803 B14592.138;44057 B14592.163;44121 B145\
    92.139;31674 B14592.177;32476 B14592.142;44823 B14592.165;44865 B14592.185;38404 B14592.178;38\
    671 B14592.146;44976 B14592.167;45030 B14592.147;38404 B14592.179;38671 B14592.150;44976 B1459\
    2.169;45030 B14592.151;44057 B14592.180;44121 B14592.154;45073 B14592.171;45097 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1258067) 67108864, degreeTerms% "12471 1;12473 \
    -1;24318 -1;25286 -1;31680 -2;32485 -2;32559 -1;34834 -1;38404 -2;38671 -2;32584 -1;34848 -1;3\
    8415 -2;38691 -2;43782 -1;43803 -1;44057 -2;44121 -2;44831 -1;44874 -1;44976 -1;45030 -1;4498\
    6 -1;45040 -1;45073 -1;45097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12473 B14592.188;24318 B14592.189;25286 B14592.128;31680 B14592.158;32485 B14592.129;32559 B14\
    592.174;34834 B14592.130;38404 B14592.159;38671 B14592.131;32584 B14592.190;34848 B14592.136;3\
    8415 B14592.162;38691 B14592.137;43782 B14592.176;43803 B14592.138;44057 B14592.163;44121 B145\
    92.139;31680 B14592.182;32485 B14592.144;44831 B14592.166;44874 B14592.186;38404 B14592.178;38\
    671 B14592.146;44976 B14592.167;45030 B14592.147;38415 B14592.184;38691 B14592.152;44986 B1459\
    2.170;45040 B14592.153;44057 B14592.180;44121 B14592.154;45073 B14592.171;45097 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1258067) 67108864, degreeTerms% "12471 1;12473 \
    -1;24318 -1;25286 -1;31680 -2;32485 -2;32559 -1;34834 -1;38404 -2;38671 -2;32584 -1;34848 -1;3\
    8415 -2;38691 -2;43782 -1;43803 -1;44057 -2;44121 -2;44831 -1;44874 -1;44976 -1;45030 -1;4498\
    6 -1;45040 -1;45073 -1;45097 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12471 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1074817) 67108864, degreeTerms% "12471 1;12472 \
    -1;23232 -1;23595 -1;43828 -1;44795 -1;31674 -1;32476 -1;44823 -1;44865 -1;31680 -2;32485 -2;4\
    4831 -2;44874 -2;38404 -2;38671 -2;44976 -2;45030 -2;38415 -1;38691 -1;44986 -1;45040 -1;4405\
    7 -1;44121 -1;45073 -1;45097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12472 B14592.191;23232 B14592.156;23595 B14592.125;31674 B14592.157;32476 B14592.127;31680 B14\
    592.158;32485 B14592.129;38404 B14592.159;38671 B14592.131;31680 B14592.160;32485 B14592.133;3\
    8404 B14592.161;38671 B14592.135;38415 B14592.162;38691 B14592.137;44057 B14592.163;44121 B145\
    92.139;43828 B14592.164;44795 B14592.194;44823 B14592.165;44865 B14592.185;44831 B14592.166;44\
    874 B14592.186;44976 B14592.167;45030 B14592.147;44831 B14592.168;44874 B14592.187;44976 B1459\
    2.169;45030 B14592.151;44986 B14592.170;45040 B14592.153;45073 B14592.171;45097 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (58099) 67108864, degreeTerms% "12476 1;1248\
    0 -1;21740 -1;23596 -2;25272 -2;32477 -4;34835 -1;38672 -2;25287 -1;32486 -2;34837 -2;3867\
    4 -4;43804 -1;44122 -2;44796 -1;44866 -2;45031 -1;44876 -1;45032 -2;45098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12480 B14592.123;21740 B14592.124;23596 B14592.125;25272 B14592.126;32477 B14592.127;25272 B14\
    592.128;32477 B14592.129;34835 B14592.130;38672 B14592.131;25287 B14592.132;32486 B14592.133;3\
    4837 B14592.134;38674 B14592.135;34837 B14592.136;38674 B14592.137;43804 B14592.138;44122 B145\
    92.139;23596 B14592.140;44796 B14592.194;32477 B14592.142;44866 B14592.185;32477 B14592.144;44\
    866 B14592.186;38672 B14592.146;45031 B14592.147;32486 B14592.148;44876 B14592.187;38674 B1459\
    2.150;45032 B14592.151;38674 B14592.152;45032 B14592.153;44122 B14592.154;45098 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (341607) 67108864, degreeTerms% "12476 1;12477 -\
    1;23233 -1;23596 -1;31675 -2;32477 -2;38405 -1;38672 -1;31681 -1;32486 -1;38406 -2;38674 -2;44\
    058 -1;44122 -1;43829 -1;44796 -1;44824 -2;44866 -2;44977 -1;45031 -1;44833 -1;44876 -1;44978 \
    -2;45032 -2;45074 -1;45098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12477 B14592.191;23233 B14592.156;23596 B14592.125;31675 B14592.157;32477 B14592.127;31675 B14\
    592.158;32477 B14592.129;38405 B14592.159;38672 B14592.131;31681 B14592.160;32486 B14592.133;3\
    8406 B14592.161;38674 B14592.135;38406 B14592.162;38674 B14592.137;44058 B14592.163;44122 B145\
    92.139;43829 B14592.164;44796 B14592.194;44824 B14592.165;44866 B14592.185;44824 B14592.166;44\
    866 B14592.186;44977 B14592.167;45031 B14592.147;44833 B14592.168;44876 B14592.187;44978 B1459\
    2.169;45032 B14592.151;44978 B14592.170;45032 B14592.153;45074 B14592.171;45098 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (38175) 8388608, degreeTerms% "12476 1;1247\
    9 -1;24297 -1;25272 -1;31675 -2;32477 -2;32562 -1;34835 -1;38405 -2;38672 -2;32566 -1;3483\
    7 -1;38406 -2;38674 -2;43783 -1;43804 -1;44058 -2;44122 -2;44824 -1;44866 -1;44977 -1;4503\
    1 -1;44978 -1;45032 -1;45074 -1;45098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12479 B14592.192;24297 B14592.173;25272 B14592.126;31675 B14592.157;32477 B14592.127;32562 B14\
    592.174;34835 B14592.130;38405 B14592.159;38672 B14592.131;32566 B14592.175;34837 B14592.134;3\
    8406 B14592.161;38674 B14592.135;43783 B14592.176;43804 B14592.138;44058 B14592.163;44122 B145\
    92.139;31675 B14592.177;32477 B14592.142;44824 B14592.165;44866 B14592.185;38405 B14592.178;38\
    672 B14592.146;44977 B14592.167;45031 B14592.147;38406 B14592.179;38674 B14592.150;44978 B1459\
    2.169;45032 B14592.151;44058 B14592.180;44122 B14592.154;45074 B14592.171;45098 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (38175) 8388608, degreeTerms% "12476 1;1247\
    9 -1;24297 -1;25272 -1;31675 -2;32477 -2;32562 -1;34835 -1;38405 -2;38672 -2;32566 -1;3483\
    7 -1;38406 -2;38674 -2;43783 -1;43804 -1;44058 -2;44122 -2;44824 -1;44866 -1;44977 -1;4503\
    1 -1;44978 -1;45032 -1;45074 -1;45098 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (44037) 4194304, degreeTerms% "12476 1;12478 -1;\
    24319 -1;25287 -1;31681 -2;32486 -2;32566 -2;34837 -2;38406 -4;38674 -4;43783 -1;43804 -1;4405\
    8 -2;44122 -2;44833 -1;44876 -1;44978 -2;45032 -2;45074 -1;45098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12478 B14592.123;24319 B14592.193;25287 B14592.132;31681 B14592.160;32486 B14592.133;32566 B14\
    592.175;34837 B14592.134;38406 B14592.161;38674 B14592.135;32566 B14592.190;34837 B14592.136;3\
    8406 B14592.162;38674 B14592.137;43783 B14592.176;43804 B14592.138;44058 B14592.163;44122 B145\
    92.139;31681 B14592.183;32486 B14592.148;44833 B14592.168;44876 B14592.187;38406 B14592.179;38\
    674 B14592.150;44978 B14592.169;45032 B14592.151;38406 B14592.184;38674 B14592.152;44978 B1459\
    2.170;45032 B14592.153;44058 B14592.180;44122 B14592.154;45074 B14592.171;45098 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12476 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (341607) 67108864, degreeTerms% "12476 1;12477 -\
    1;23233 -1;23596 -1;43829 -1;44796 -1;31675 -2;32477 -2;44824 -2;44866 -2;38405 -1;38672 -1;44\
    977 -1;45031 -1;31681 -1;32486 -1;44833 -1;44876 -1;38406 -2;38674 -2;44978 -2;45032 -2;44058 \
    -1;44122 -1;45074 -1;45098 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12477 B14592.191;23233 B14592.156;23596 B14592.125;31675 B14592.157;32477 B14592.127;31675 B14\
    592.158;32477 B14592.129;38405 B14592.159;38672 B14592.131;31681 B14592.160;32486 B14592.133;3\
    8406 B14592.161;38674 B14592.135;38406 B14592.162;38674 B14592.137;44058 B14592.163;44122 B145\
    92.139;43829 B14592.164;44796 B14592.194;44824 B14592.165;44866 B14592.185;44824 B14592.166;44\
    866 B14592.186;44977 B14592.167;45031 B14592.147;44833 B14592.168;44876 B14592.187;44978 B1459\
    2.169;45032 B14592.151;44978 B14592.170;45032 B14592.153;45074 B14592.171;45098 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14752


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-278325) 16777216, degreeTerms% "12481 1;12485 -\
    1;21742 -1;23598 -2;25276 -1;32481 -2;25292 -2;32490 -4;34841 -2;38677 -4;34853 -1;38694 -2;43\
    805 -1;44125 -2;44800 -1;44873 -1;44882 -2;45036 -2;45043 -1;45101 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12485 B14592.123;21742 B14592.124;23598 B14592.125;25276 B14592.126;32481 B14592.127;25292 B14\
    592.128;32490 B14592.129;34841 B14592.130;38677 B14592.131;25292 B14592.132;32490 B14592.133;3\
    4841 B14592.134;38677 B14592.135;34853 B14592.136;38694 B14592.137;43805 B14592.138;44125 B145\
    92.139;23598 B14592.140;44800 B14592.194;32481 B14592.142;44873 B14592.185;32490 B14592.144;44\
    882 B14592.186;38677 B14592.146;45036 B14592.147;32490 B14592.148;44882 B14592.187;38677 B1459\
    2.150;45036 B14592.151;38694 B14592.152;45043 B14592.153;44125 B14592.154;45101 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-425447) 67108864, degreeTerms% "12481 1;12482 -\
    1;23225 -1;23598 -1;31668 -1;32481 -1;31669 -2;32490 -2;38409 -2;38677 -2;38418 -1;38694 -1;44\
    061 -1;44125 -1;43816 -1;44800 -1;44830 -1;44873 -1;44839 -2;44882 -2;44982 -2;45036 -2;44989 \
    -1;45043 -1;45077 -1;45101 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12482 B14592.191;23225 B14592.156;23598 B14592.125;31668 B14592.157;32481 B14592.127;31669 B14\
    592.158;32490 B14592.129;38409 B14592.159;38677 B14592.131;31669 B14592.160;32490 B14592.133;3\
    8409 B14592.161;38677 B14592.135;38418 B14592.162;38694 B14592.137;44061 B14592.163;44125 B145\
    92.139;43816 B14592.164;44800 B14592.194;44830 B14592.165;44873 B14592.185;44839 B14592.166;44\
    882 B14592.186;44982 B14592.167;45036 B14592.147;44839 B14592.168;44882 B14592.187;44982 B1459\
    2.169;45036 B14592.151;44989 B14592.170;45043 B14592.153;45077 B14592.171;45101 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-20695) 33554432, degreeTerms% "12481 1;1248\
    4 -1;24298 -1;25276 -1;31668 -2;32481 -2;32567 -2;34841 -2;38409 -4;38677 -4;43784 -1;4380\
    5 -1;44061 -2;44125 -2;44830 -1;44873 -1;44982 -2;45036 -2;45077 -1;45101 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12484 B14592.123;24298 B14592.173;25276 B14592.126;31668 B14592.157;32481 B14592.127;32567 B14\
    592.174;34841 B14592.130;38409 B14592.159;38677 B14592.131;32567 B14592.175;34841 B14592.134;3\
    8409 B14592.161;38677 B14592.135;43784 B14592.176;43805 B14592.138;44061 B14592.163;44125 B145\
    92.139;31668 B14592.177;32481 B14592.142;44830 B14592.165;44873 B14592.185;38409 B14592.178;38\
    677 B14592.146;44982 B14592.167;45036 B14592.147;38409 B14592.179;38677 B14592.150;44982 B1459\
    2.169;45036 B14592.151;44061 B14592.180;44125 B14592.154;45077 B14592.171;45101 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-100401) 67108864, degreeTerms% "12481 1;12483 -\
    1;24320 -1;25292 -1;31669 -2;32490 -2;32567 -1;34841 -1;38409 -2;38677 -2;32585 -1;34853 -1;38\
    418 -2;38694 -2;43784 -1;43805 -1;44061 -2;44125 -2;44839 -1;44882 -1;44982 -1;45036 -1;44989 \
    -1;45043 -1;45077 -1;45101 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12483 B14592.188;24320 B14592.189;25292 B14592.128;31669 B14592.158;32490 B14592.129;32567 B14\
    592.174;34841 B14592.130;38409 B14592.159;38677 B14592.131;32585 B14592.190;34853 B14592.136;3\
    8418 B14592.162;38694 B14592.137;43784 B14592.176;43805 B14592.138;44061 B14592.163;44125 B145\
    92.139;31669 B14592.182;32490 B14592.144;44839 B14592.166;44882 B14592.186;38409 B14592.178;38\
    677 B14592.146;44982 B14592.167;45036 B14592.147;38418 B14592.184;38694 B14592.152;44989 B1459\
    2.170;45043 B14592.153;44061 B14592.180;44125 B14592.154;45077 B14592.171;45101 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-100401) 67108864, degreeTerms% "12481 1;12483 -\
    1;24320 -1;25292 -1;31669 -2;32490 -2;32567 -1;34841 -1;38409 -2;38677 -2;32585 -1;34853 -1;38\
    418 -2;38694 -2;43784 -1;43805 -1;44061 -2;44125 -2;44839 -1;44882 -1;44982 -1;45036 -1;44989 \
    -1;45043 -1;45077 -1;45101 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12481 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-425447) 67108864, degreeTerms% "12481 1;12482 -\
    1;23225 -1;23598 -1;43816 -1;44800 -1;31668 -1;32481 -1;44830 -1;44873 -1;31669 -2;32490 -2;44\
    839 -2;44882 -2;38409 -2;38677 -2;44982 -2;45036 -2;38418 -1;38694 -1;44989 -1;45043 -1;44061 \
    -1;44125 -1;45077 -1;45101 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12482 B14592.191;23225 B14592.156;23598 B14592.125;31668 B14592.157;32481 B14592.127;31669 B14\
    592.158;32490 B14592.129;38409 B14592.159;38677 B14592.131;31669 B14592.160;32490 B14592.133;3\
    8409 B14592.161;38677 B14592.135;38418 B14592.162;38694 B14592.137;44061 B14592.163;44125 B145\
    92.139;43816 B14592.164;44800 B14592.194;44830 B14592.165;44873 B14592.185;44839 B14592.166;44\
    882 B14592.186;44982 B14592.167;45036 B14592.147;44839 B14592.168;44882 B14592.187;44982 B1459\
    2.169;45036 B14592.151;44989 B14592.170;45043 B14592.153;45077 B14592.171;45101 B14592.155"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-427271) 67108864, degreeTerms% "12486 1;12491 -\
    1;21743 -1;23599 -2;25274 -1;32482 -2;25289 -1;32491 -2;34838 -1;38678 -2;25293 -1;32494 -2;34\
    839 -1;38680 -2;34851 -1;38697 -2;43806 -1;44128 -2;44798 -1;44869 -1;44877 -1;45037 -1;44880 \
    -1;45038 -1;45045 -1;45102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12491 B14592.123;21743 B14592.124;23599 B14592.125;25274 B14592.126;32482 B14592.127;25289 B14\
    592.128;32491 B14592.129;34838 B14592.130;38678 B14592.131;25293 B14592.132;32494 B14592.133;3\
    4839 B14592.134;38680 B14592.135;34851 B14592.136;38697 B14592.137;43806 B14592.138;44128 B145\
    92.139;23599 B14592.140;44798 B14592.194;32482 B14592.142;44869 B14592.185;32491 B14592.144;44\
    877 B14592.186;38678 B14592.146;45037 B14592.147;32494 B14592.148;44880 B14592.187;38680 B1459\
    2.150;45038 B14592.151;38697 B14592.152;45045 B14592.153;44128 B14592.154;45102 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-739901) 67108864, degreeTerms% "12486 1;12487 -\
    1;23235 -1;23599 -1;31677 -1;32482 -1;31683 -1;32491 -1;38410 -1;38678 -1;31686 -1;32494 -1;38\
    412 -1;38680 -1;38421 -1;38697 -1;44064 -1;44128 -1;43830 -1;44798 -1;44826 -1;44869 -1;44834 \
    -1;44877 -1;44983 -1;45037 -1;44837 -1;44880 -1;44984 -1;45038 -1;44991 -1;45045 -1;45078 -1;4\
    5102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12487 B14592.191;23235 B14592.156;23599 B14592.125;31677 B14592.157;32482 B14592.127;31683 B14\
    592.158;32491 B14592.129;38410 B14592.159;38678 B14592.131;31686 B14592.160;32494 B14592.133;3\
    8412 B14592.161;38680 B14592.135;38421 B14592.162;38697 B14592.137;44064 B14592.163;44128 B145\
    92.139;43830 B14592.164;44798 B14592.194;44826 B14592.165;44869 B14592.185;44834 B14592.166;44\
    877 B14592.186;44983 B14592.167;45037 B14592.147;44837 B14592.168;44880 B14592.187;44984 B1459\
    2.169;45038 B14592.151;44991 B14592.170;45045 B14592.153;45078 B14592.171;45102 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-72059) 16777216, degreeTerms% "12486 1;1249\
    0 -1;24294 -1;25274 -1;31677 -2;32482 -2;32553 -1;34838 -1;38410 -2;38678 -2;32560 -1;3483\
    9 -1;38412 -2;38680 -2;43785 -1;43806 -1;44064 -2;44128 -2;44826 -1;44869 -1;44983 -1;4503\
    7 -1;44984 -1;45038 -1;45078 -1;45102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12490 B14592.123;24294 B14592.173;25274 B14592.126;31677 B14592.157;32482 B14592.127;32553 B14\
    592.174;34838 B14592.130;38410 B14592.159;38678 B14592.131;32560 B14592.175;34839 B14592.134;3\
    8412 B14592.161;38680 B14592.135;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B145\
    92.139;31677 B14592.177;32482 B14592.142;44826 B14592.165;44869 B14592.185;38410 B14592.178;38\
    678 B14592.146;44983 B14592.167;45037 B14592.147;38412 B14592.179;38680 B14592.150;44984 B1459\
    2.169;45038 B14592.151;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-122387) 67108864, degreeTerms% "12486 1;12489 -\
    1;24304 -1;25289 -1;31683 -2;32491 -2;32553 -1;34838 -1;38410 -2;38678 -2;32573 -1;34851 -1;38\
    421 -2;38697 -2;43785 -1;43806 -1;44064 -2;44128 -2;44834 -1;44877 -1;44983 -1;45037 -1;44991 \
    -1;45045 -1;45078 -1;45102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12489 B14592.123;24304 B14592.189;25289 B14592.128;31683 B14592.158;32491 B14592.129;32553 B14\
    592.174;34838 B14592.130;38410 B14592.159;38678 B14592.131;32573 B14592.190;34851 B14592.136;3\
    8421 B14592.162;38697 B14592.137;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B145\
    92.139;31683 B14592.182;32491 B14592.144;44834 B14592.166;44877 B14592.186;38410 B14592.178;38\
    678 B14592.146;44983 B14592.167;45037 B14592.147;38421 B14592.184;38697 B14592.152;44991 B1459\
    2.170;45045 B14592.153;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-479771) 67108864, degreeTerms% "12486 1;12488 \
    -1;24321 -1;25293 -1;31686 -2;32494 -2;32560 -1;34839 -1;38412 -2;38680 -2;32573 -1;34851 -1;3\
    8421 -2;38697 -2;43785 -1;43806 -1;44064 -2;44128 -2;44837 -1;44880 -1;44984 -1;45038 -1;4499\
    1 -1;45045 -1;45078 -1;45102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12488 B14592.123;24321 B14592.193;25293 B14592.132;31686 B14592.160;32494 B14592.133;32560 B14\
    592.175;34839 B14592.134;38412 B14592.161;38680 B14592.135;32573 B14592.190;34851 B14592.136;3\
    8421 B14592.162;38697 B14592.137;43785 B14592.176;43806 B14592.138;44064 B14592.163;44128 B145\
    92.139;31686 B14592.183;32494 B14592.148;44837 B14592.168;44880 B14592.187;38412 B14592.179;38\
    680 B14592.150;44984 B14592.169;45038 B14592.151;38421 B14592.184;38697 B14592.152;44991 B1459\
    2.170;45045 B14592.153;44064 B14592.180;44128 B14592.154;45078 B14592.171;45102 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12486 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-739901) 67108864, degreeTerms% "12486 1;12\
    487 -1;23235 -1;23599 -1;43830 -1;44798 -1;31677 -1;32482 -1;44826 -1;44869 -1;31683 -1;32\
    491 -1;44834 -1;44877 -1;38410 -1;38678 -1;44983 -1;45037 -1;31686 -1;32494 -1;44837 -1;44\
    880 -1;38412 -1;38680 -1;44984 -1;45038 -1;38421 -1;38697 -1;44991 -1;45045 -1;44064 -1;44\
    128 -1;45078 -1;45102 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12487 B14592.191;23235 B14592.156;23599 B14592.125;31677 B14592.157;32482 B14592.127;31683 B14\
    592.158;32491 B14592.129;38410 B14592.159;38678 B14592.131;31686 B14592.160;32494 B14592.133;3\
    8412 B14592.161;38680 B14592.135;38421 B14592.162;38697 B14592.137;44064 B14592.163;44128 B145\
    92.139;43830 B14592.164;44798 B14592.194;44826 B14592.165;44869 B14592.185;44834 B14592.166;44\
    877 B14592.186;44983 B14592.167;45037 B14592.147;44837 B14592.168;44880 B14592.187;44984 B1459\
    2.169;45038 B14592.151;44991 B14592.170;45045 B14592.153;45078 B14592.171;45102 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-107735) 16777216, degreeTerms% "12492 1;12496 \
    -1;21744 -1;23600 -2;25277 -1;32484 -2;25290 -2;32492 -4;34840 -2;38682 -4;34850 -1;38695 -2;4\
    3807 -1;44129 -2;44799 -1;44871 -1;44879 -2;45039 -2;45044 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12496 B14592.123;21744 B14592.124;23600 B14592.125;25277 B14592.126;32484 B14592.127;25290 B14\
    592.128;32492 B14592.129;34840 B14592.130;38682 B14592.131;25290 B14592.132;32492 B14592.133;3\
    4840 B14592.134;38682 B14592.135;34850 B14592.136;38695 B14592.137;43807 B14592.138;44129 B145\
    92.139;23600 B14592.140;44799 B14592.194;32484 B14592.142;44871 B14592.185;32492 B14592.144;44\
    879 B14592.186;38682 B14592.146;45039 B14592.147;32492 B14592.148;44879 B14592.187;38682 B1459\
    2.150;45039 B14592.151;38695 B14592.152;45044 B14592.153;44129 B14592.154;45103 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-386455) 67108864, degreeTerms% "12492 1;12493 \
    -1;23236 -1;23600 -1;31679 -1;32484 -1;31684 -2;32492 -2;38414 -2;38682 -2;38419 -1;38695 -1;4\
    4065 -1;44129 -1;43831 -1;44799 -1;44828 -1;44871 -1;44836 -2;44879 -2;44985 -2;45039 -2;4499\
    0 -1;45044 -1;45079 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12493 B14592.191;23236 B14592.156;23600 B14592.125;31679 B14592.157;32484 B14592.127;31684 B14\
    592.158;32492 B14592.129;38414 B14592.159;38682 B14592.131;31684 B14592.160;32492 B14592.133;3\
    8414 B14592.161;38682 B14592.135;38419 B14592.162;38695 B14592.137;44065 B14592.163;44129 B145\
    92.139;43831 B14592.164;44799 B14592.194;44828 B14592.165;44871 B14592.185;44836 B14592.166;44\
    879 B14592.186;44985 B14592.167;45039 B14592.147;44836 B14592.168;44879 B14592.187;44985 B1459\
    2.169;45039 B14592.151;44990 B14592.170;45044 B14592.153;45079 B14592.171;45103 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-325135) 33554432, degreeTerms% "12492 1;12495 \
    -1;24299 -1;25277 -1;31679 -2;32484 -2;32563 -2;34840 -2;38414 -4;38682 -4;43787 -1;43807 -1;4\
    4065 -2;44129 -2;44828 -1;44871 -1;44985 -2;45039 -2;45079 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12495 B14592.123;24299 B14592.173;25277 B14592.126;31679 B14592.157;32484 B14592.127;32563 B14\
    592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32563 B14592.175;34840 B14592.134;3\
    8414 B14592.161;38682 B14592.135;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B145\
    92.139;31679 B14592.177;32484 B14592.142;44828 B14592.165;44871 B14592.185;38414 B14592.178;38\
    682 B14592.146;44985 B14592.167;45039 B14592.147;38414 B14592.179;38682 B14592.150;44985 B1459\
    2.169;45039 B14592.151;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-9307) 16777216, degreeTerms% "12492 1;1249\
    4 -1;24305 -1;25290 -1;31684 -2;32492 -2;32563 -1;34840 -1;38414 -2;38682 -2;32557 -1;3485\
    0 -1;38419 -2;38695 -2;43787 -1;43807 -1;44065 -2;44129 -2;44836 -1;44879 -1;44985 -1;4503\
    9 -1;44990 -1;45044 -1;45079 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12494 B14592.188;24305 B14592.195;25290 B14592.128;31684 B14592.158;32492 B14592.129;32563 B14\
    592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32557 B14592.190;34850 B14592.136;3\
    8419 B14592.162;38695 B14592.137;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B145\
    92.139;31684 B14592.182;32492 B14592.144;44836 B14592.166;44879 B14592.186;38414 B14592.178;38\
    682 B14592.146;44985 B14592.167;45039 B14592.147;38419 B14592.184;38695 B14592.152;44990 B1459\
    2.170;45044 B14592.153;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14768


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9307) 16777216, degreeTerms% "12492 1;1249\
    4 -1;24305 -1;25290 -1;31684 -2;32492 -2;32563 -1;34840 -1;38414 -2;38682 -2;32557 -1;3485\
    0 -1;38419 -2;38695 -2;43787 -1;43807 -1;44065 -2;44129 -2;44836 -1;44879 -1;44985 -1;4503\
    9 -1;44990 -1;45044 -1;45079 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12494 B14592.188;24305 B14592.195;25290 B14592.128;31684 B14592.158;32492 B14592.129;32563 B14\
    592.174;34840 B14592.130;38414 B14592.159;38682 B14592.131;32557 B14592.190;34850 B14592.136;3\
    8419 B14592.162;38695 B14592.137;43787 B14592.176;43807 B14592.138;44065 B14592.163;44129 B145\
    92.139;31684 B14592.182;32492 B14592.144;44836 B14592.166;44879 B14592.186;38414 B14592.178;38\
    682 B14592.146;44985 B14592.167;45039 B14592.147;38419 B14592.184;38695 B14592.152;44990 B1459\
    2.170;45044 B14592.153;44065 B14592.180;44129 B14592.154;45079 B14592.171;45103 B14592.155"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12492 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-386455) 67108864, degreeTerms% "12492 1;12493 -\
    1;23236 -1;23600 -1;43831 -1;44799 -1;31679 -1;32484 -1;44828 -1;44871 -1;31684 -2;32492 -2;44\
    836 -2;44879 -2;38414 -2;38682 -2;44985 -2;45039 -2;38419 -1;38695 -1;44990 -1;45044 -1;44065 \
    -1;44129 -1;45079 -1;45103 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12493 B14592.191;23236 B14592.156;23600 B14592.125;31679 B14592.157;32484 B14592.127;31684 B14\
    592.158;32492 B14592.129;38414 B14592.159;38682 B14592.131;31684 B14592.160;32492 B14592.133;3\
    8414 B14592.161;38682 B14592.135;38419 B14592.162;38695 B14592.137;44065 B14592.163;44129 B145\
    92.139;43831 B14592.164;44799 B14592.194;44828 B14592.165;44871 B14592.185;44836 B14592.166;44\
    879 B14592.186;44985 B14592.167;45039 B14592.147;44836 B14592.168;44879 B14592.187;44985 B1459\
    2.169;45039 B14592.151;44990 B14592.170;45044 B14592.153;45079 B14592.171;45103 B14592.155"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-375895) 67108864, degreeTerms% "12497 1;12500 -\
    1;21748 -1;23606 -2;25307 -3;32513 -6;34862 -3;38709 -6;43808 -1;44139 -2;44801 -1;44891 -3;45\
    058 -3;45104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12500 B14592.123;21748 B14592.124;23606 B14592.125;25307 B14592.126;32513 B14592.127;25307 B14\
    592.128;32513 B14592.129;34862 B14592.130;38709 B14592.131;25307 B14592.132;32513 B14592.133;3\
    4862 B14592.134;38709 B14592.135;34862 B14592.136;38709 B14592.137;43808 B14592.138;44139 B145\
    92.139;23606 B14592.140;44801 B14592.141;32513 B14592.142;44891 B14592.143;32513 B14592.144;44\
    891 B14592.145;38709 B14592.146;45058 B14592.147;32513 B14592.148;44891 B14592.149;38709 B1459\
    2.150;45058 B14592.151;38709 B14592.152;45058 B14592.153;44139 B14592.154;45104 B14592.155"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-82383) 33554432, degreeTerms% "12497 1;1249\
    8 -1;23223 -1;23606 -1;31667 -3;32513 -3;38433 -3;38709 -3;44075 -1;44139 -1;43813 -1;4480\
    1 -1;44864 -3;44891 -3;45004 -3;45058 -3;45080 -1;45104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12498 B14592.191;23223 B14592.156;23606 B14592.125;31667 B14592.157;32513 B14592.127;31667 B14\
    592.158;32513 B14592.129;38433 B14592.159;38709 B14592.131;31667 B14592.160;32513 B14592.133;3\
    8433 B14592.161;38709 B14592.135;38433 B14592.162;38709 B14592.137;44075 B14592.163;44139 B145\
    92.139;43813 B14592.164;44801 B14592.141;44864 B14592.165;44891 B14592.143;44864 B14592.166;44\
    891 B14592.145;45004 B14592.167;45058 B14592.147;44864 B14592.168;44891 B14592.149;45004 B1459\
    2.169;45058 B14592.151;45004 B14592.170;45058 B14592.153;45080 B14592.171;45104 B14592.155"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -\
    1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44\
    075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12499 B14592.172;24322 B14592.173;25307 B14592.126;31667 B14592.157;32513 B14592.127;32586 B14\
    592.174;34862 B14592.130;38433 B14592.159;38709 B14592.131;32586 B14592.175;34862 B14592.134;3\
    8433 B14592.161;38709 B14592.135;43789 B14592.176;43808 B14592.138;44075 B14592.163;44139 B145\
    92.139;31667 B14592.177;32513 B14592.142;44864 B14592.165;44891 B14592.143;38433 B14592.178;38\
    709 B14592.146;45004 B14592.167;45058 B14592.147;38433 B14592.179;38709 B14592.150;45004 B1459\
    2.169;45058 B14592.151;44075 B14592.180;44139 B14592.154;45080 B14592.171;45104 B14592.155"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -\
    1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44\
    075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-337159) 67108864, degreeTerms% "12497 1;12499 -\
    1;24322 -1;25307 -1;31667 -2;32513 -2;32586 -2;34862 -2;38433 -4;38709 -4;43789 -1;43808 -1;44\
    075 -2;44139 -2;44864 -1;44891 -1;45004 -2;45058 -2;45080 -1;45104 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12497 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-82383) 33554432, degreeTerms% "12497 1;1249\
    8 -1;23223 -1;23606 -1;43813 -1;44801 -1;31667 -3;32513 -3;44864 -3;44891 -3;38433 -3;3870\
    9 -3;45004 -3;45058 -3;44075 -1;44139 -1;45080 -1;45104 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12498 B14592.191;23223 B14592.156;23606 B14592.125;31667 B14592.157;32513 B14592.127;31667 B14\
    592.158;32513 B14592.129;38433 B14592.159;38709 B14592.131;31667 B14592.160;32513 B14592.133;3\
    8433 B14592.161;38709 B14592.135;38433 B14592.162;38709 B14592.137;44075 B14592.163;44139 B145\
    92.139;43813 B14592.164;44801 B14592.141;44864 B14592.165;44891 B14592.143;44864 B14592.166;44\
    891 B14592.145;45004 B14592.167;45058 B14592.147;44864 B14592.168;44891 B14592.149;45004 B1459\
    2.169;45058 B14592.151;45004 B14592.170;45058 B14592.153;45080 B14592.171;45104 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-238425) 67108864, degreeTerms% "12501 1;12505 -\
    1;21749 -1;23608 -2;25302 -2;32514 -4;34856 -1;38710 -2;25308 -1;32516 -2;34861 -2;38712 -4;43\
    809 -1;44141 -2;44803 -1;44888 -2;45059 -1;44892 -1;45060 -2;45105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12505 B14592.123;21749 B14592.124;23608 B14592.125;25302 B14592.126;32514 B14592.127;25302 B14\
    592.128;32514 B14592.129;34856 B14592.130;38710 B14592.131;25308 B14592.132;32516 B14592.133;3\
    4861 B14592.134;38712 B14592.135;34861 B14592.136;38712 B14592.137;43809 B14592.138;44141 B145\
    92.139;23608 B14592.140;44803 B14592.141;32514 B14592.142;44888 B14592.185;32514 B14592.144;44\
    888 B14592.186;38710 B14592.146;45059 B14592.147;32516 B14592.148;44892 B14592.187;38712 B1459\
    2.150;45060 B14592.151;38712 B14592.152;45060 B14592.153;44141 B14592.154;45105 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-840345) 67108864, degreeTerms% "12501 1;12502 -\
    1;23227 -1;23608 -1;31671 -2;32514 -2;38434 -1;38710 -1;31673 -1;32516 -1;38436 -2;38712 -2;44\
    077 -1;44141 -1;43817 -1;44803 -1;44853 -2;44888 -2;45005 -1;45059 -1;44860 -1;44892 -1;45006 \
    -2;45060 -2;45081 -1;45105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12502 B14592.191;23227 B14592.156;23608 B14592.125;31671 B14592.157;32514 B14592.127;31671 B14\
    592.158;32514 B14592.129;38434 B14592.159;38710 B14592.131;31673 B14592.160;32516 B14592.133;3\
    8436 B14592.161;38712 B14592.135;38436 B14592.162;38712 B14592.137;44077 B14592.163;44141 B145\
    92.139;43817 B14592.164;44803 B14592.141;44853 B14592.165;44888 B14592.185;44853 B14592.166;44\
    888 B14592.186;45005 B14592.167;45059 B14592.147;44860 B14592.168;44892 B14592.187;45006 B1459\
    2.169;45060 B14592.151;45006 B14592.170;45060 B14592.153;45081 B14592.171;45105 B14592.155"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-114319) 8388608, degreeTerms% "12501 1;12504 -\
    1;24306 -1;25302 -1;31671 -2;32514 -2;32558 -1;34856 -1;38434 -2;38710 -2;32574 -1;34861 -1;38\
    436 -2;38712 -2;43790 -1;43809 -1;44077 -2;44141 -2;44853 -1;44888 -1;45005 -1;45059 -1;45006 \
    -1;45060 -1;45081 -1;45105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12504 B14592.192;24306 B14592.173;25302 B14592.126;31671 B14592.157;32514 B14592.127;32558 B14\
    592.174;34856 B14592.130;38434 B14592.159;38710 B14592.131;32574 B14592.175;34861 B14592.134;3\
    8436 B14592.161;38712 B14592.135;43790 B14592.176;43809 B14592.138;44077 B14592.163;44141 B145\
    92.139;31671 B14592.177;32514 B14592.142;44853 B14592.165;44888 B14592.185;38434 B14592.178;38\
    710 B14592.146;45005 B14592.167;45059 B14592.147;38436 B14592.179;38712 B14592.150;45006 B1459\
    2.169;45060 B14592.151;44077 B14592.180;44141 B14592.154;45081 B14592.171;45105 B14592.155"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-114319) 8388608, degreeTerms% "12501 1;12504 -\
    1;24306 -1;25302 -1;31671 -2;32514 -2;32558 -1;34856 -1;38434 -2;38710 -2;32574 -1;34861 -1;38\
    436 -2;38712 -2;43790 -1;43809 -1;44077 -2;44141 -2;44853 -1;44888 -1;45005 -1;45059 -1;45006 \
    -1;45060 -1;45081 -1;45105 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-23381) 16777216, degreeTerms% "12501 1;12503 -\
    1;24323 -1;25308 -1;31673 -2;32516 -2;32574 -2;34861 -2;38436 -4;38712 -4;43790 -1;43809 -1;44\
    077 -2;44141 -2;44860 -1;44892 -1;45006 -2;45060 -2;45081 -1;45105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12503 B14592.123;24323 B14592.193;25308 B14592.132;31673 B14592.160;32516 B14592.133;32574 B14\
    592.175;34861 B14592.134;38436 B14592.161;38712 B14592.135;32574 B14592.190;34861 B14592.136;3\
    8436 B14592.162;38712 B14592.137;43790 B14592.176;43809 B14592.138;44077 B14592.163;44141 B145\
    92.139;31673 B14592.183;32516 B14592.148;44860 B14592.168;44892 B14592.187;38436 B14592.179;38\
    712 B14592.150;45006 B14592.169;45060 B14592.151;38436 B14592.184;38712 B14592.152;45006 B1459\
    2.170;45060 B14592.153;44077 B14592.180;44141 B14592.154;45081 B14592.171;45105 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12501 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-840345) 67108864, degreeTerms% "12501 1;12502 \
    -1;23227 -1;23608 -1;43817 -1;44803 -1;31671 -2;32514 -2;44853 -2;44888 -2;38434 -1;38710 -1;4\
    5005 -1;45059 -1;31673 -1;32516 -1;44860 -1;44892 -1;38436 -2;38712 -2;45006 -2;45060 -2;4407\
    7 -1;44141 -1;45081 -1;45105 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12502 B14592.191;23227 B14592.156;23608 B14592.125;31671 B14592.157;32514 B14592.127;31671 B14\
    592.158;32514 B14592.129;38434 B14592.159;38710 B14592.131;31673 B14592.160;32516 B14592.133;3\
    8436 B14592.161;38712 B14592.135;38436 B14592.162;38712 B14592.137;44077 B14592.163;44141 B145\
    92.139;43817 B14592.164;44803 B14592.141;44853 B14592.165;44888 B14592.185;44853 B14592.166;44\
    888 B14592.186;45005 B14592.167;45059 B14592.147;44860 B14592.168;44892 B14592.187;45006 B1459\
    2.169;45060 B14592.151;45006 B14592.170;45060 B14592.153;45081 B14592.171;45105 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-972579) 33554432, degreeTerms% "12506 1;12510 \
    -1;21750 -1;23609 -2;25299 -2;32517 -4;34854 -1;38713 -2;25309 -1;32523 -2;34857 -2;38720 -4;4\
    3810 -1;44146 -2;44801 -1;44883 -2;45061 -1;44891 -1;45063 -2;45106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12510 B14592.123;21750 B14592.124;23609 B14592.125;25299 B14592.126;32517 B14592.127;25299 B14\
    592.128;32517 B14592.129;34854 B14592.130;38713 B14592.131;25309 B14592.132;32523 B14592.133;3\
    4857 B14592.134;38720 B14592.135;34857 B14592.136;38720 B14592.137;43810 B14592.138;44146 B145\
    92.139;23609 B14592.140;44801 B14592.194;32517 B14592.142;44883 B14592.185;32517 B14592.144;44\
    883 B14592.186;38713 B14592.146;45061 B14592.147;32523 B14592.148;44891 B14592.187;38720 B1459\
    2.150;45063 B14592.151;38720 B14592.152;45063 B14592.153;44146 B14592.154;45106 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-123317) 16777216, degreeTerms% "12506 1;12507 \
    -1;23239 -1;23609 -1;31691 -2;32517 -2;38437 -1;38713 -1;31697 -1;32523 -1;38444 -2;38720 -2;4\
    4082 -1;44146 -1;43832 -1;44801 -1;44848 -2;44883 -2;45007 -1;45061 -1;44858 -1;44891 -1;4500\
    9 -2;45063 -2;45082 -1;45106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12507 B14592.191;23239 B14592.156;23609 B14592.125;31691 B14592.157;32517 B14592.127;31691 B14\
    592.158;32517 B14592.129;38437 B14592.159;38713 B14592.131;31697 B14592.160;32523 B14592.133;3\
    8444 B14592.161;38720 B14592.135;38444 B14592.162;38720 B14592.137;44082 B14592.163;44146 B145\
    92.139;43832 B14592.164;44801 B14592.194;44848 B14592.165;44883 B14592.185;44848 B14592.166;44\
    883 B14592.186;45007 B14592.167;45061 B14592.147;44858 B14592.168;44891 B14592.187;45009 B1459\
    2.169;45063 B14592.151;45009 B14592.170;45063 B14592.153;45082 B14592.171;45106 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14768
end
end

/- ENReplay.Batches.Degree.B0231 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14784


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-858571) 33554432, degreeTerms% "12506 1;12509 -\
    1;24300 -1;25299 -1;31691 -2;32517 -2;32552 -1;34854 -1;38437 -2;38713 -2;32568 -1;34857 -1;38\
    444 -2;38720 -2;43792 -1;43810 -1;44082 -2;44146 -2;44848 -1;44883 -1;45007 -1;45061 -1;45009 \
    -1;45063 -1;45082 -1;45106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12509 B14784.0;24300 B14784.1;25299 B14784.2;31691 B14784.3;32517 B14784.4;32552 B14784.5;3485\
    4 B14784.6;38437 B14784.7;38713 B14784.8;32568 B14784.9;34857 B14784.10;38444 B14784.11;38720 \
    B14784.12;43792 B14784.13;43810 B14784.14;44082 B14784.15;44146 B14784.16;31691 B14784.17;3251\
    7 B14784.18;44848 B14784.19;44883 B14784.20;38437 B14784.21;38713 B14784.22;45007 B14784.23;45\
    061 B14784.24;38444 B14784.25;38720 B14784.26;45009 B14784.27;45063 B14784.28;44082 B14784.29;\
    44146 B14784.30;45082 B14784.31;45106 B14784.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-858571) 33554432, degreeTerms% "12506 1;12509 -\
    1;24300 -1;25299 -1;31691 -2;32517 -2;32552 -1;34854 -1;38437 -2;38713 -2;32568 -1;34857 -1;38\
    444 -2;38720 -2;43792 -1;43810 -1;44082 -2;44146 -2;44848 -1;44883 -1;45007 -1;45061 -1;45009 \
    -1;45063 -1;45082 -1;45106 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2114065) 67108864, degreeTerms% "12506 1;12508 \
    -1;24324 -1;25309 -1;31697 -2;32523 -2;32568 -2;34857 -2;38444 -4;38720 -4;43792 -1;43810 -1;4\
    4082 -2;44146 -2;44858 -1;44891 -1;45009 -2;45063 -2;45082 -1;45106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12508 B14784.33;24324 B14784.34;25309 B14784.35;31697 B14784.36;32523 B14784.37;32568 B14\
      784.9;34857 B14784.10;38444 B14784.11;38720 B14784.12;32568 B14784.38;34857 B14784.39;38\
      444 B14784.40;38720 B14784.41;43792 B14784.13;43810 B14784.14;44082 B14784.15;44146 B147\
      84.16;31697 B14784.42;32523 B14784.43;44858 B14784.44;44891 B14784.45;38444 B14784.25;38\
      720 B14784.26;45009 B14784.27;45063 B14784.28;38444 B14784.46;38720 B14784.47;45009 B147\
      84.48;45063 B14784.49;44082 B14784.29;44146 B14784.30;45082 B14784.31;45106 B14784.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12506 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-123317) 16777216, degreeTerms% "12506 1;12507 -\
    1;23239 -1;23609 -1;43832 -1;44801 -1;31691 -2;32517 -2;44848 -2;44883 -2;38437 -1;38713 -1;45\
    007 -1;45061 -1;31697 -1;32523 -1;44858 -1;44891 -1;38444 -2;38720 -2;45009 -2;45063 -2;44082 \
    -1;44146 -1;45082 -1;45106 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12507 B14784.50;23239 B14784.51;23609 B14784.52;31691 B14784.3;32517 B14784.4;31691 B14784.53;\
    32517 B14784.54;38437 B14784.7;38713 B14784.8;31697 B14784.36;32523 B14784.37;38444 B14784.11;\
    38720 B14784.12;38444 B14784.40;38720 B14784.41;44082 B14784.15;44146 B14784.16;43832 B14784.5\
    5;44801 B14784.56;44848 B14784.19;44883 B14784.20;44848 B14784.57;44883 B14784.58;45007 B14784\
    .23;45061 B14784.24;44858 B14784.44;44891 B14784.45;45009 B14784.27;45063 B14784.28;45009 B147\
    84.48;45063 B14784.49;45082 B14784.31;45106 B14784.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-259495) 33554432, degreeTerms% "12511 1;12515 -\
    1;21751 -1;23610 -2;25300 -1;32518 -2;25303 -2;32520 -4;34855 -2;38715 -4;34859 -1;38721 -2;43\
    811 -1;44147 -2;44802 -1;44885 -1;44886 -2;45062 -2;45064 -1;45107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12515 B14784.33;21751 B14784.59;23610 B14784.52;25300 B14784.2;32518 B14784.4;25303 B14784.60;\
    32520 B14784.54;34855 B14784.6;38715 B14784.8;25303 B14784.35;32520 B14784.37;34855 B14784.10;\
    38715 B14784.12;34859 B14784.39;38721 B14784.41;43811 B14784.14;44147 B14784.16;23610 B14784.6\
    1;44802 B14784.56;32518 B14784.18;44885 B14784.20;32520 B14784.62;44886 B14784.58;38715 B14784\
    .22;45062 B14784.24;32520 B14784.43;44886 B14784.45;38715 B14784.26;45062 B14784.28;38721 B147\
    84.47;45064 B14784.49;44147 B14784.30;45107 B14784.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-719843) 67108864, degreeTerms% "12511 1;12512 -\
    1;23240 -1;23610 -1;31692 -1;32518 -1;31694 -2;32520 -2;38439 -2;38715 -2;38445 -1;38721 -1;44\
    083 -1;44147 -1;43833 -1;44802 -1;44850 -1;44885 -1;44851 -2;44886 -2;45008 -2;45062 -2;45010 \
    -1;45064 -1;45083 -1;45107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12512 B14784.50;23240 B14784.51;23610 B14784.52;31692 B14784.3;32518 B14784.4;31694 B14784.53;\
    32520 B14784.54;38439 B14784.7;38715 B14784.8;31694 B14784.36;32520 B14784.37;38439 B14784.11;\
    38715 B14784.12;38445 B14784.40;38721 B14784.41;44083 B14784.15;44147 B14784.16;43833 B14784.5\
    5;44802 B14784.56;44850 B14784.19;44885 B14784.20;44851 B14784.57;44886 B14784.58;45008 B14784\
    .23;45062 B14784.24;44851 B14784.44;44886 B14784.45;45008 B14784.27;45062 B14784.28;45010 B147\
    84.48;45064 B14784.49;45083 B14784.31;45107 B14784.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-700403) 67108864, degreeTerms% "12511 1;12514 -\
    1;24301 -1;25300 -1;31692 -2;32518 -2;32554 -2;34855 -2;38439 -4;38715 -4;43793 -1;43811 -1;44\
    083 -2;44147 -2;44850 -1;44885 -1;45008 -2;45062 -2;45083 -1;45107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12514 B14784.33;24301 B14784.1;25300 B14784.2;31692 B14784.3;32518 B14784.4;32554 B14784.5;348\
    55 B14784.6;38439 B14784.7;38715 B14784.8;32554 B14784.9;34855 B14784.10;38439 B14784.11;3871\
    5 B14784.12;43793 B14784.13;43811 B14784.14;44083 B14784.15;44147 B14784.16;31692 B14784.17;32\
    518 B14784.18;44850 B14784.19;44885 B14784.20;38439 B14784.21;38715 B14784.22;45008 B14784.23;\
    45062 B14784.24;38439 B14784.25;38715 B14784.26;45008 B14784.27;45062 B14784.28;44083 B14784.2\
    9;44147 B14784.30;45083 B14784.31;45107 B14784.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-386469) 67108864, degreeTerms% "12511 1;12513 -\
    1;24307 -1;25303 -1;31694 -2;32520 -2;32554 -1;34855 -1;38439 -2;38715 -2;32570 -1;34859 -1;38\
    445 -2;38721 -2;43793 -1;43811 -1;44083 -2;44147 -2;44851 -1;44886 -1;45008 -1;45062 -1;45010 \
    -1;45064 -1;45083 -1;45107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12513 B14784.63;24307 B14784.64;25303 B14784.60;31694 B14784.53;32520 B14784.54;32554 B14\
      784.5;34855 B14784.6;38439 B14784.7;38715 B14784.8;32570 B14784.38;34859 B14784.39;3844\
      5 B14784.40;38721 B14784.41;43793 B14784.13;43811 B14784.14;44083 B14784.15;44147 B14784\
      .16;31694 B14784.65;32520 B14784.62;44851 B14784.57;44886 B14784.58;38439 B14784.21;3871\
      5 B14784.22;45008 B14784.23;45062 B14784.24;38445 B14784.46;38721 B14784.47;45010 B14784\
      .48;45064 B14784.49;44083 B14784.29;44147 B14784.30;45083 B14784.31;45107 B14784.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-386469) 67108864, degreeTerms% "12511 1;12513 -\
    1;24307 -1;25303 -1;31694 -2;32520 -2;32554 -1;34855 -1;38439 -2;38715 -2;32570 -1;34859 -1;38\
    445 -2;38721 -2;43793 -1;43811 -1;44083 -2;44147 -2;44851 -1;44886 -1;45008 -1;45062 -1;45010 \
    -1;45064 -1;45083 -1;45107 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12511 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-719843) 67108864, degreeTerms% "12511 1;12512 -\
    1;23240 -1;23610 -1;43833 -1;44802 -1;31692 -1;32518 -1;44850 -1;44885 -1;31694 -2;32520 -2;44\
    851 -2;44886 -2;38439 -2;38715 -2;45008 -2;45062 -2;38445 -1;38721 -1;45010 -1;45064 -1;44083 \
    -1;44147 -1;45083 -1;45107 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12512 B14784.50;23240 B14784.51;23610 B14784.52;31692 B14784.3;32518 B14784.4;31694 B14784.53;\
    32520 B14784.54;38439 B14784.7;38715 B14784.8;31694 B14784.36;32520 B14784.37;38439 B14784.11;\
    38715 B14784.12;38445 B14784.40;38721 B14784.41;44083 B14784.15;44147 B14784.16;43833 B14784.5\
    5;44802 B14784.56;44850 B14784.19;44885 B14784.20;44851 B14784.57;44886 B14784.58;45008 B14784\
    .23;45062 B14784.24;44851 B14784.44;44886 B14784.45;45008 B14784.27;45062 B14784.28;45010 B147\
    84.48;45064 B14784.49;45083 B14784.31;45107 B14784.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-373685) 33554432, degreeTerms% "12516 1;12520 \
    -1;22181 -1;23666 -1;25362 -1;32642 -2;28287 -1;32698 -1;38722 -1;28533 -1;33336 -1;35250 -1;3\
    9189 -2;38287 -1;43921 -1;44178 -1;32174 -1;43854 -1;35283 -1;43959 -2;38343 -1;39261 -1;4422\
    5 -1;40961 -1;45108 -1;41568 -1;45226 -2;45150 -1;45256 -1;45283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12520 B14784.66;22181 B14784.67;23666 B14784.68;25362 B14784.69;32642 B14784.70;28287 B14784.7\
    1;32642 B14784.72;32698 B14784.73;38722 B14784.74;28533 B14784.75;33336 B14784.76;35250 B14784\
    .77;39189 B14784.78;38287 B14784.79;39189 B14784.80;43921 B14784.81;44178 B14784.82;32174 B147\
    84.83;43854 B14784.84;35283 B14784.85;43959 B14784.86;38343 B14784.87;43959 B14784.88;39261 B1\
    4784.89;44225 B14784.90;40961 B14784.91;45108 B14784.92;41568 B14784.93;45226 B14784.94;45150 \
    B14784.95;45226 B14784.96;45256 B14784.97;45283 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-373685) 33554432, degreeTerms% "12516 1;12520 \
    -1;22181 -1;23666 -1;28287 -1;32642 -2;25362 -1;32698 -1;38722 -1;28533 -1;33336 -1;38287 -1;3\
    9189 -2;35250 -1;43921 -1;44178 -1;32174 -1;43854 -1;38343 -1;43959 -2;35283 -1;39261 -1;4422\
    5 -1;40961 -1;45108 -1;45150 -1;45226 -2;41568 -1;45256 -1;45283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12520 B14784.66;22181 B14784.67;23666 B14784.68;25362 B14784.69;32642 B14784.70;28287 B14784.7\
    1;32642 B14784.72;32698 B14784.73;38722 B14784.74;28533 B14784.75;33336 B14784.76;35250 B14784\
    .77;39189 B14784.78;38287 B14784.79;39189 B14784.80;43921 B14784.81;44178 B14784.82;32174 B147\
    84.83;43854 B14784.84;35283 B14784.85;43959 B14784.86;38343 B14784.87;43959 B14784.88;39261 B1\
    4784.89;44225 B14784.90;40961 B14784.91;45108 B14784.92;41568 B14784.93;45226 B14784.94;45150 \
    B14784.95;45226 B14784.96;45256 B14784.97;45283 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-404213) 33554432, degreeTerms% "12516 1;12519 \
    -1;22220 -1;25362 -1;28287 -1;32642 -1;23685 -1;32698 -2;38722 -1;32200 -1;35250 -1;38287 -1;3\
    9189 -1;43834 -1;43921 -2;44178 -1;28587 -1;35283 -1;38343 -1;43959 -1;33373 -1;39261 -2;4422\
    5 -1;40986 -1;41568 -1;45150 -1;45226 -1;45126 -1;45256 -2;45283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12519 B14784.66;22220 B14784.99;25362 B14784.69;28287 B14784.100;32642 B14784.70;23685 B14784.\
    101;32698 B14784.73;32698 B14784.102;38722 B14784.74;32200 B14784.103;35250 B14784.77;38287 B1\
    4784.104;39189 B14784.78;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;285\
    87 B14784.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;33373 B14784.109;39261 B14784.8\
    9;39261 B14784.110;44225 B14784.90;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14\
    784.94;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-404213) 33554432, degreeTerms% "12516 1;12519 \
    -1;22220 -1;28287 -1;25362 -1;32642 -1;23685 -1;32698 -2;38722 -1;32200 -1;38287 -1;35250 -1;3\
    9189 -1;43834 -1;43921 -2;44178 -1;28587 -1;38343 -1;35283 -1;43959 -1;33373 -1;39261 -2;4422\
    5 -1;40986 -1;45150 -1;41568 -1;45226 -1;45126 -1;45256 -2;45283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12519 B14784.66;22220 B14784.99;25362 B14784.69;28287 B14784.100;32642 B14784.70;23685 B14784.\
    101;32698 B14784.73;32698 B14784.102;38722 B14784.74;32200 B14784.103;35250 B14784.77;38287 B1\
    4784.104;39189 B14784.78;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;285\
    87 B14784.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;33373 B14784.109;39261 B14784.8\
    9;39261 B14784.110;44225 B14784.90;40986 B14784.111;41568 B14784.93;45150 B14784.112;45226 B14\
    784.94;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1007861) 67108864, degreeTerms% "12516 1;1\
    2518 -1;25852 -1;28533 -2;33336 -1;32200 -2;35250 -2;38287 -2;39189 -2;43834 -1;43921 -2;4\
    4178 -1;37220 -1;40961 -2;45108 -1;40986 -2;41568 -2;45150 -2;45226 -2;45126 -1;45256 -2;4\
    5283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12518 B14784.115;25852 B14784.116;28533 B14784.75;28533 B14784.117;33336 B14784.76;32200 B1478\
    4.103;35250 B14784.77;38287 B14784.104;39189 B14784.78;32200 B14784.118;38287 B14784.79;35250 \
    B14784.119;39189 B14784.80;43834 B14784.105;43921 B14784.81;43921 B14784.106;44178 B14784.82;3\
    7220 B14784.120;40961 B14784.91;40961 B14784.121;45108 B14784.92;40986 B14784.111;41568 B14784\
    .93;45150 B14784.112;45226 B14784.94;40986 B14784.122;45150 B14784.95;41568 B14784.123;45226 B\
    14784.96;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12516 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-726539) 67108864, degreeTerms% "12516 1;12517 \
    -1;25864 -1;32174 -2;43854 -1;28587 -2;35283 -2;38343 -2;43959 -2;33373 -1;39261 -2;44225 -1;3\
    7220 -1;40961 -2;45108 -1;40986 -2;41568 -2;45150 -2;45226 -2;45126 -1;45256 -2;45283 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12517 B14784.115;25864 B14784.124;32174 B14784.83;32174 B14784.125;43854 B14784.84;28587 B1478\
    4.107;35283 B14784.85;38343 B14784.108;43959 B14784.86;28587 B14784.126;38343 B14784.87;35283 \
    B14784.127;43959 B14784.88;33373 B14784.109;39261 B14784.89;39261 B14784.110;44225 B14784.90;3\
    7220 B14784.120;40961 B14784.91;40961 B14784.121;45108 B14784.92;40986 B14784.111;41568 B14784\
    .93;45150 B14784.112;45226 B14784.94;40986 B14784.122;45150 B14784.95;41568 B14784.123;45226 B\
    14784.96;45126 B14784.113;45256 B14784.97;45256 B14784.114;45283 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14800


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-441821) 33554432, degreeTerms% "12521 1;12527 -\
    1;22182 -1;23667 -1;25363 -1;32643 -1;28282 -1;32646 -1;32683 -1;38723 -1;28534 -1;33337 -1;35\
    252 -1;39191 -1;38288 -1;39193 -1;43922 -1;44180 -1;32166 -1;43844 -1;35280 -1;43950 -1;38304 \
    -1;43935 -1;39236 -1;44205 -1;40963 -1;45110 -1;41569 -1;45227 -1;45153 -1;45229 -1;45249 -1;4\
    5284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12527 B14784.115;22182 B14784.67;23667 B14784.68;25363 B14784.69;32643 B14784.70;28282 B14784.\
    71;32646 B14784.72;32683 B14784.73;38723 B14784.74;28534 B14784.75;33337 B14784.76;35252 B1478\
    4.77;39191 B14784.78;38288 B14784.79;39193 B14784.80;43922 B14784.81;44180 B14784.82;32166 B14\
    784.83;43844 B14784.128;35280 B14784.85;43950 B14784.86;38304 B14784.87;43935 B14784.88;39236 \
    B14784.89;44205 B14784.129;40963 B14784.91;45110 B14784.92;41569 B14784.93;45227 B14784.94;451\
    53 B14784.95;45229 B14784.96;45249 B14784.97;45284 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-415011) 16777216, degreeTerms% "12521 1;12526 -\
    1;22185 -1;23667 -1;28293 -1;32643 -1;25366 -1;32646 -1;32659 -1;38723 -1;28540 -1;33337 -1;38\
    291 -1;39191 -1;35254 -1;39193 -1;43924 -1;44180 -1;32180 -1;43844 -1;38328 -1;43950 -1;35269 \
    -1;43935 -1;39219 -1;44205 -1;40967 -1;45110 -1;45151 -1;45227 -1;41570 -1;45229 -1;45238 -1;4\
    5284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12526 B14784.115;22185 B14784.130;23667 B14784.68;28293 B14784.100;32643 B14784.70;25366 B1478\
    4.131;32646 B14784.72;32659 B14784.102;38723 B14784.74;28540 B14784.117;33337 B14784.76;38291 \
    B14784.104;39191 B14784.78;35254 B14784.119;39193 B14784.80;43924 B14784.106;44180 B14784.82;3\
    2180 B14784.125;43844 B14784.128;38328 B14784.108;43950 B14784.86;35269 B14784.127;43935 B1478\
    4.88;39219 B14784.110;44205 B14784.129;40967 B14784.121;45110 B14784.92;45151 B14784.112;4522\
    7 B14784.94;41570 B14784.123;45229 B14784.96;45238 B14784.114;45284 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (94705) 8388608, degreeTerms% "12521 1;12525 \
    -1;22213 -1;25363 -1;28293 -1;32643 -1;23675 -1;32683 -1;32659 -1;38723 -1;32202 -1;35252 \
    -1;38291 -1;39191 -1;43835 -1;43922 -1;43924 -1;44180 -1;28584 -1;35280 -1;38328 -1;43950 \
    -1;33352 -1;39236 -1;39219 -1;44205 -1;40981 -1;41569 -1;45151 -1;45227 -1;45121 -1;45249 \
    -1;45238 -1;45284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12525 B14784.115;22213 B14784.99;25363 B14784.69;28293 B14784.100;32643 B14784.70;23675 B14784\
    .132;32683 B14784.73;32659 B14784.102;38723 B14784.74;32202 B14784.103;35252 B14784.77;38291 B\
    14784.104;39191 B14784.78;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;28\
    584 B14784.107;35280 B14784.85;38328 B14784.108;43950 B14784.86;33352 B14784.133;39236 B14784.\
    89;39219 B14784.110;44205 B14784.129;40981 B14784.111;41569 B14784.93;45151 B14784.112;45227 B\
    14784.94;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-30491) 67108864, degreeTerms% "12521 1;1252\
    4 -1;22195 -1;28282 -1;25366 -1;32646 -1;23675 -1;32683 -1;32659 -1;38723 -1;32170 -1;3828\
    8 -1;35254 -1;39193 -1;43835 -1;43922 -1;43924 -1;44180 -1;28551 -1;38304 -1;35269 -1;4393\
    5 -1;33352 -1;39236 -1;39219 -1;44205 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;4524\
    9 -1;45238 -1;45284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12524 B14784.115;22195 B14784.135;28282 B14784.71;25366 B14784.131;32646 B14784.72;23675 B1478\
    4.132;32683 B14784.73;32659 B14784.102;38723 B14784.74;32170 B14784.118;38288 B14784.79;35254 \
    B14784.119;39193 B14784.80;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;2\
    8551 B14784.126;38304 B14784.87;35269 B14784.127;43935 B14784.88;33352 B14784.133;39236 B14784\
    .89;39219 B14784.110;44205 B14784.129;40974 B14784.122;45153 B14784.95;41570 B14784.123;45229 \
    B14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (101507) 67108864, degreeTerms% "12521 1;1252\
    3 -1;25853 -1;28534 -1;28540 -1;33337 -1;32202 -1;35252 -1;38291 -1;39191 -1;32170 -1;3828\
    8 -1;35254 -1;39193 -1;43835 -1;43922 -1;43924 -1;44180 -1;37221 -1;40963 -1;40967 -1;4511\
    0 -1;40981 -1;41569 -1;45151 -1;45227 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;4524\
    9 -1;45238 -1;45284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12523 B14784.115;25853 B14784.116;28534 B14784.75;28540 B14784.117;33337 B14784.76;32202 B1478\
    4.103;35252 B14784.77;38291 B14784.104;39191 B14784.78;32170 B14784.118;38288 B14784.79;35254 \
    B14784.119;39193 B14784.80;43835 B14784.105;43922 B14784.81;43924 B14784.106;44180 B14784.82;3\
    7221 B14784.120;40963 B14784.91;40967 B14784.121;45110 B14784.92;40981 B14784.111;41569 B14784\
    .93;45151 B14784.112;45227 B14784.94;40974 B14784.122;45153 B14784.95;41570 B14784.123;45229 B\
    14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12521 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-31259) 4194304, degreeTerms% "12521 1;1252\
    2 -1;25860 -1;32166 -1;32180 -1;43844 -1;28584 -1;35280 -1;38328 -1;43950 -1;28551 -1;3830\
    4 -1;35269 -1;43935 -1;33352 -1;39236 -1;39219 -1;44205 -1;37221 -1;40963 -1;40967 -1;4511\
    0 -1;40981 -1;41569 -1;45151 -1;45227 -1;40974 -1;45153 -1;41570 -1;45229 -1;45121 -1;4524\
    9 -1;45238 -1;45284 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12522 B14784.115;25860 B14784.136;32166 B14784.83;32180 B14784.125;43844 B14784.128;28584 B147\
    84.107;35280 B14784.85;38328 B14784.108;43950 B14784.86;28551 B14784.126;38304 B14784.87;3526\
    9 B14784.127;43935 B14784.88;33352 B14784.133;39236 B14784.89;39219 B14784.110;44205 B14784.12\
    9;37221 B14784.120;40963 B14784.91;40967 B14784.121;45110 B14784.92;40981 B14784.111;41569 B14\
    784.93;45151 B14784.112;45227 B14784.94;40974 B14784.122;45153 B14784.95;41570 B14784.123;4522\
    9 B14784.96;45121 B14784.134;45249 B14784.97;45238 B14784.114;45284 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1025405) 33554432, degreeTerms% "12528 1;12\
    534 -1;22183 -1;23668 -1;25364 -1;32645 -1;28288 -1;32648 -1;32699 -1;38725 -1;28535 -1;33\
    339 -1;35251 -1;39192 -1;38290 -1;39195 -1;43923 -1;44181 -1;32157 -1;43855 -1;35276 -1;43\
    961 -1;38339 -1;43963 -1;39254 -1;44226 -1;40955 -1;45111 -1;41548 -1;45228 -1;45154 -1;45\
    230 -1;45257 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12534 B14784.115;22183 B14784.67;23668 B14784.68;25364 B14784.69;32645 B14784.70;28288 B14784.\
    71;32648 B14784.72;32699 B14784.73;38725 B14784.74;28535 B14784.75;33339 B14784.76;35251 B1478\
    4.77;39192 B14784.78;38290 B14784.79;39195 B14784.80;43923 B14784.81;44181 B14784.82;32157 B14\
    784.83;43855 B14784.84;35276 B14784.85;43961 B14784.86;38339 B14784.87;43963 B14784.88;39254 B\
    14784.89;44226 B14784.90;40955 B14784.91;45111 B14784.92;41548 B14784.93;45228 B14784.94;4515\
    4 B14784.95;45230 B14784.96;45257 B14784.97;45285 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-10017) 524288, degreeTerms% "12528 1;12533 \
    -1;22186 -1;23668 -1;28294 -1;32645 -1;25370 -1;32648 -1;32701 -1;38725 -1;28541 -1;33339 \
    -1;38292 -1;39192 -1;35257 -1;39195 -1;43925 -1;44181 -1;32176 -1;43855 -1;38345 -1;43961 \
    -1;35285 -1;43963 -1;39263 -1;44226 -1;40969 -1;45111 -1;45152 -1;45228 -1;41575 -1;45230 \
    -1;45258 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12533 B14784.115;22186 B14784.130;23668 B14784.68;28294 B14784.100;32645 B14784.70;25370 B1478\
    4.131;32648 B14784.72;32701 B14784.102;38725 B14784.74;28541 B14784.117;33339 B14784.76;38292 \
    B14784.104;39192 B14784.78;35257 B14784.119;39195 B14784.80;43925 B14784.106;44181 B14784.82;3\
    2176 B14784.125;43855 B14784.84;38345 B14784.108;43961 B14784.86;35285 B14784.127;43963 B14784\
    .88;39263 B14784.110;44226 B14784.90;40969 B14784.121;45111 B14784.92;45152 B14784.112;45228 B\
    14784.94;41575 B14784.123;45230 B14784.96;45258 B14784.114;45285 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1520289) 33554432, degreeTerms% "12528 1;12\
    532 -1;22221 -1;25364 -1;28294 -1;32645 -1;23686 -1;32699 -1;32701 -1;38725 -1;32201 -1;35\
    251 -1;38292 -1;39192 -1;43836 -1;43923 -1;43925 -1;44181 -1;28572 -1;35276 -1;38345 -1;43\
    961 -1;33370 -1;39254 -1;39263 -1;44226 -1;40978 -1;41548 -1;45152 -1;45228 -1;45127 -1;45\
    257 -1;45258 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12532 B14784.115;22221 B14784.99;25364 B14784.69;28294 B14784.100;32645 B14784.70;23686 B14784\
    .101;32699 B14784.73;32701 B14784.102;38725 B14784.74;32201 B14784.103;35251 B14784.77;38292 B\
    14784.104;39192 B14784.78;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;28\
    572 B14784.107;35276 B14784.85;38345 B14784.108;43961 B14784.86;33370 B14784.109;39254 B14784.\
    89;39263 B14784.110;44226 B14784.90;40978 B14784.111;41548 B14784.93;45152 B14784.112;45228 B1\
    4784.94;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1156515) 33554432, degreeTerms% "12528 1;12\
    531 -1;22222 -1;28288 -1;25370 -1;32648 -1;23686 -1;32699 -1;32701 -1;38725 -1;32203 -1;38\
    290 -1;35257 -1;39195 -1;43836 -1;43923 -1;43925 -1;44181 -1;28577 -1;38339 -1;35285 -1;43\
    963 -1;33370 -1;39254 -1;39263 -1;44226 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;45\
    257 -1;45258 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12531 B14784.115;22222 B14784.135;28288 B14784.71;25370 B14784.131;32648 B14784.72;23686 B1478\
    4.101;32699 B14784.73;32701 B14784.102;38725 B14784.74;32203 B14784.118;38290 B14784.79;35257 \
    B14784.119;39195 B14784.80;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;2\
    8577 B14784.126;38339 B14784.87;35285 B14784.127;43963 B14784.88;33370 B14784.109;39254 B14784\
    .89;39263 B14784.110;44226 B14784.90;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B\
    14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-748709) 33554432, degreeTerms% "12528 1;12\
    530 -1;25854 -1;28535 -1;28541 -1;33339 -1;32201 -1;35251 -1;38292 -1;39192 -1;32203 -1;38\
    290 -1;35257 -1;39195 -1;43836 -1;43923 -1;43925 -1;44181 -1;37214 -1;40955 -1;40969 -1;45\
    111 -1;40978 -1;41548 -1;45152 -1;45228 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;45\
    257 -1;45258 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12530 B14784.115;25854 B14784.116;28535 B14784.75;28541 B14784.117;33339 B14784.76;32201 B1478\
    4.103;35251 B14784.77;38292 B14784.104;39192 B14784.78;32203 B14784.118;38290 B14784.79;35257 \
    B14784.119;39195 B14784.80;43836 B14784.105;43923 B14784.81;43925 B14784.106;44181 B14784.82;3\
    7214 B14784.138;40955 B14784.91;40969 B14784.121;45111 B14784.92;40978 B14784.111;41548 B14784\
    .93;45152 B14784.112;45228 B14784.94;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B\
    14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12528 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3308199) 67108864, degreeTerms% "12528 1;1\
    2529 -1;25846 -1;32157 -1;32176 -1;43855 -1;28572 -1;35276 -1;38345 -1;43961 -1;28577 -1;3\
    8339 -1;35285 -1;43963 -1;33370 -1;39254 -1;39263 -1;44226 -1;37214 -1;40955 -1;40969 -1;4\
    5111 -1;40978 -1;41548 -1;45152 -1;45228 -1;40987 -1;45154 -1;41575 -1;45230 -1;45127 -1;4\
    5257 -1;45258 -1;45285 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12529 B14784.115;25846 B14784.124;32157 B14784.83;32176 B14784.125;43855 B14784.84;28572 B1478\
    4.107;35276 B14784.85;38345 B14784.108;43961 B14784.86;28577 B14784.126;38339 B14784.87;35285 \
    B14784.127;43963 B14784.88;33370 B14784.109;39254 B14784.89;39263 B14784.110;44226 B14784.90;3\
    7214 B14784.138;40955 B14784.91;40969 B14784.121;45111 B14784.92;40978 B14784.111;41548 B14784\
    .93;45152 B14784.112;45228 B14784.94;40987 B14784.122;45154 B14784.95;41575 B14784.123;45230 B\
    14784.96;45127 B14784.137;45257 B14784.97;45258 B14784.114;45285 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 \
    -1;22187 -1;23669 -1;25367 -1;32649 -3;28290 -1;38726 -1;28542 -1;33342 -1;35255 -2;39198 -3;3\
    8294 -2;43926 -3;44184 -2;32178 -1;43837 -1;40968 -1;45115 -1;41571 -1;45231 -3;45155 -1;4528\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.\
    71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B1478\
    4.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14\
    784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B\
    14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;4515\
    5 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 \
    -1;22187 -1;23669 -1;28290 -1;32649 -3;25367 -1;38726 -1;28542 -1;33342 -1;38294 -2;39198 -3;3\
    5255 -2;43926 -3;44184 -2;32178 -1;43837 -1;40968 -1;45115 -1;45155 -1;45231 -3;41571 -1;4528\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.\
    71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B1478\
    4.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14\
    784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B\
    14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;4515\
    5 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 \
    -1;22187 -1;25367 -1;28290 -1;32649 -3;23669 -1;38726 -1;32178 -1;35255 -2;38294 -2;39198 -3;4\
    3837 -1;43926 -3;44184 -2;28542 -1;33342 -1;40968 -1;41571 -1;45155 -1;45231 -3;45115 -1;4528\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.\
    71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B1478\
    4.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14\
    784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B\
    14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;4515\
    5 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-733799) 67108864, degreeTerms% "12535 1;12537 \
    -1;22187 -1;28290 -1;25367 -1;32649 -3;23669 -1;38726 -1;32178 -1;38294 -2;35255 -2;39198 -3;4\
    3837 -1;43926 -3;44184 -2;28542 -1;33342 -1;40968 -1;45155 -1;41571 -1;45231 -3;45115 -1;4528\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12537 B14784.139;22187 B14784.67;23669 B14784.68;25367 B14784.69;32649 B14784.70;28290 B14784.\
    71;32649 B14784.72;32649 B14784.73;38726 B14784.74;28542 B14784.75;33342 B14784.76;35255 B1478\
    4.77;39198 B14784.78;38294 B14784.79;39198 B14784.80;43926 B14784.81;44184 B14784.82;32178 B14\
    784.83;43837 B14784.84;35255 B14784.85;43926 B14784.86;38294 B14784.87;43926 B14784.88;39198 B\
    14784.89;44184 B14784.90;40968 B14784.91;45115 B14784.92;41571 B14784.93;45231 B14784.94;4515\
    5 B14784.95;45231 B14784.96;45231 B14784.97;45286 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14816


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (637065) 67108864, degreeTerms% "12535 1;1253\
    6 -1;25855 -1;28542 -2;33342 -1;32178 -2;35255 -2;38294 -2;39198 -2;43837 -1;43926 -2;4418\
    4 -1;37222 -1;40968 -4;45115 -2;41571 -2;45155 -2;45231 -4;45286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12536 B14784.140;25855 B14784.116;28542 B14784.75;28542 B14784.117;33342 B14784.76;32178 B1478\
    4.103;35255 B14784.77;38294 B14784.104;39198 B14784.78;32178 B14784.118;38294 B14784.79;35255 \
    B14784.119;39198 B14784.80;43837 B14784.105;43926 B14784.81;43926 B14784.106;44184 B14784.82;3\
    7222 B14784.120;40968 B14784.91;40968 B14784.121;45115 B14784.92;40968 B14784.141;41571 B14784\
    .93;45155 B14784.112;45231 B14784.94;40968 B14784.142;45155 B14784.95;41571 B14784.123;45231 B\
    14784.96;45115 B14784.143;45231 B14784.97;45231 B14784.114;45286 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12535 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (637065) 67108864, degreeTerms% "12535 1;1253\
    6 -1;25855 -1;32178 -2;43837 -1;28542 -2;35255 -2;38294 -2;43926 -2;33342 -1;39198 -2;4418\
    4 -1;37222 -1;40968 -4;45115 -2;41571 -2;45155 -2;45231 -4;45286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12536 B14784.140;25855 B14784.116;28542 B14784.75;28542 B14784.117;33342 B14784.76;32178 B1478\
    4.103;35255 B14784.77;38294 B14784.104;39198 B14784.78;32178 B14784.118;38294 B14784.79;35255 \
    B14784.119;39198 B14784.80;43837 B14784.105;43926 B14784.81;43926 B14784.106;44184 B14784.82;3\
    7222 B14784.120;40968 B14784.91;40968 B14784.121;45115 B14784.92;40968 B14784.141;41571 B14784\
    .93;45155 B14784.112;45231 B14784.94;40968 B14784.142;45155 B14784.95;41571 B14784.123;45231 B\
    14784.96;45115 B14784.143;45231 B14784.97;45231 B14784.114;45286 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-324721) 67108864, degreeTerms% "12538 1;12544 -\
    1;22188 -1;23670 -1;25368 -1;32650 -1;28295 -1;32652 -1;32676 -1;38728 -1;28537 -1;33340 -1;35\
    253 -1;39196 -1;38296 -1;39200 -1;43927 -1;44185 -1;32179 -1;43850 -1;35262 -1;43944 -1;38334 \
    -1;43955 -1;39228 -1;44213 -1;40964 -1;45114 -1;41553 -1;45232 -1;45157 -1;45233 -1;45244 -1;4\
    5287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12544 B14784.115;22188 B14784.67;23670 B14784.68;25368 B14784.69;32650 B14784.70;28295 B14784.\
    71;32652 B14784.72;32676 B14784.73;38728 B14784.74;28537 B14784.75;33340 B14784.76;35253 B1478\
    4.77;39196 B14784.78;38296 B14784.79;39200 B14784.80;43927 B14784.81;44185 B14784.82;32179 B14\
    784.83;43850 B14784.84;35262 B14784.85;43944 B14784.86;38334 B14784.87;43955 B14784.88;39228 B\
    14784.89;44213 B14784.90;40964 B14784.91;45114 B14784.92;41553 B14784.144;45232 B14784.94;4515\
    7 B14784.95;45233 B14784.96;45244 B14784.97;45287 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-770903) 67108864, degreeTerms% "12538 1;12543 -\
    1;22189 -1;23670 -1;28291 -1;32650 -1;25371 -1;32652 -1;32694 -1;38728 -1;28538 -1;33340 -1;38\
    293 -1;39196 -1;35256 -1;39200 -1;43929 -1;44185 -1;32181 -1;43850 -1;38321 -1;43944 -1;35287 \
    -1;43955 -1;39249 -1;44213 -1;40966 -1;45114 -1;45156 -1;45232 -1;41573 -1;45233 -1;45253 -1;4\
    5287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12543 B14784.115;22189 B14784.130;23670 B14784.68;28291 B14784.100;32650 B14784.70;25371 B1478\
    4.131;32652 B14784.72;32694 B14784.102;38728 B14784.74;28538 B14784.117;33340 B14784.76;38293 \
    B14784.104;39196 B14784.78;35256 B14784.119;39200 B14784.80;43929 B14784.106;44185 B14784.82;3\
    2181 B14784.125;43850 B14784.84;38321 B14784.108;43944 B14784.86;35287 B14784.127;43955 B14784\
    .88;39249 B14784.110;44213 B14784.90;40966 B14784.121;45114 B14784.92;45156 B14784.112;45232 B\
    14784.94;41573 B14784.123;45233 B14784.96;45253 B14784.114;45287 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-982035) 67108864, degreeTerms% "12538 1;12542 -\
    1;22202 -1;25368 -1;28291 -1;32650 -1;23682 -1;32676 -1;32694 -1;38728 -1;32161 -1;35253 -1;38\
    293 -1;39196 -1;43838 -1;43927 -1;43929 -1;44185 -1;28559 -1;35262 -1;38321 -1;43944 -1;33366 \
    -1;39228 -1;39249 -1;44213 -1;40959 -1;41553 -1;45156 -1;45232 -1;45125 -1;45244 -1;45253 -1;4\
    5287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12542 B14784.115;22202 B14784.99;25368 B14784.69;28291 B14784.100;32650 B14784.70;23682 B14784\
    .101;32676 B14784.73;32694 B14784.102;38728 B14784.74;32161 B14784.103;35253 B14784.77;38293 B\
    14784.104;39196 B14784.78;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;28\
    559 B14784.107;35262 B14784.85;38321 B14784.108;43944 B14784.86;33366 B14784.109;39228 B14784.\
    89;39249 B14784.110;44213 B14784.90;40959 B14784.111;41553 B14784.144;45156 B14784.112;45232 B\
    14784.94;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (85723) 67108864, degreeTerms% "12538 1;1254\
    1 -1;22217 -1;28295 -1;25371 -1;32652 -1;23682 -1;32676 -1;32694 -1;38728 -1;32191 -1;3829\
    6 -1;35256 -1;39200 -1;43838 -1;43927 -1;43929 -1;44185 -1;28586 -1;38334 -1;35287 -1;4395\
    5 -1;33366 -1;39228 -1;39249 -1;44213 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;4524\
    4 -1;45253 -1;45287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12541 B14784.115;22217 B14784.135;28295 B14784.71;25371 B14784.131;32652 B14784.72;23682 B1478\
    4.101;32676 B14784.73;32694 B14784.102;38728 B14784.74;32191 B14784.118;38296 B14784.79;35256 \
    B14784.119;39200 B14784.80;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;2\
    8586 B14784.126;38334 B14784.87;35287 B14784.127;43955 B14784.88;33366 B14784.109;39228 B14784\
    .89;39249 B14784.110;44213 B14784.90;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 B\
    14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (156119) 67108864, degreeTerms% "12538 1;1254\
    0 -1;25841 -1;28537 -1;28538 -1;33340 -1;32161 -1;35253 -1;38293 -1;39196 -1;32191 -1;3829\
    6 -1;35256 -1;39200 -1;43838 -1;43927 -1;43929 -1;44185 -1;37211 -1;40964 -1;40966 -1;4511\
    4 -1;40959 -1;41553 -1;45156 -1;45232 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;4524\
    4 -1;45253 -1;45287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12540 B14784.115;25841 B14784.116;28537 B14784.75;28538 B14784.117;33340 B14784.76;32161 B1478\
    4.103;35253 B14784.77;38293 B14784.104;39196 B14784.78;32191 B14784.118;38296 B14784.79;35256 \
    B14784.119;39200 B14784.80;43838 B14784.105;43927 B14784.81;43929 B14784.106;44185 B14784.82;3\
    7211 B14784.120;40964 B14784.91;40966 B14784.121;45114 B14784.92;40959 B14784.111;41553 B14784\
    .144;45156 B14784.112;45232 B14784.94;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 \
    B14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12538 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-24745) 2097152, degreeTerms% "12538 1;1253\
    9 -1;25863 -1;32179 -1;32181 -1;43850 -1;28559 -1;35262 -1;38321 -1;43944 -1;28586 -1;3833\
    4 -1;35287 -1;43955 -1;33366 -1;39228 -1;39249 -1;44213 -1;37211 -1;40964 -1;40966 -1;4511\
    4 -1;40959 -1;41553 -1;45156 -1;45232 -1;40989 -1;45157 -1;41573 -1;45233 -1;45125 -1;4524\
    4 -1;45253 -1;45287 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12539 B14784.115;25863 B14784.124;32179 B14784.83;32181 B14784.125;43850 B14784.84;28559 B1478\
    4.107;35262 B14784.85;38321 B14784.108;43944 B14784.86;28586 B14784.126;38334 B14784.87;35287 \
    B14784.127;43955 B14784.88;33366 B14784.109;39228 B14784.89;39249 B14784.110;44213 B14784.90;3\
    7211 B14784.120;40964 B14784.91;40966 B14784.121;45114 B14784.92;40959 B14784.111;41553 B14784\
    .144;45156 B14784.112;45232 B14784.94;40989 B14784.122;45157 B14784.95;41573 B14784.123;45233 \
    B14784.96;45125 B14784.137;45244 B14784.97;45253 B14784.114;45287 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-822425) 67108864, degreeTerms% "12545 1;12547 -\
    1;22190 -1;23671 -1;25372 -1;32653 -1;28281 -1;32680 -2;38729 -1;28543 -1;33343 -1;35265 -1;39\
    212 -1;38298 -2;39231 -2;43930 -2;44198 -2;32165 -1;43840 -1;35279 -1;43948 -1;40971 -1;45116 \
    -1;41576 -1;45234 -1;45167 -1;45247 -2;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12547 B14784.139;22190 B14784.67;23671 B14784.68;25372 B14784.69;32653 B14784.70;28281 B14784.\
    71;32680 B14784.72;32680 B14784.73;38729 B14784.74;28543 B14784.75;33343 B14784.76;35265 B1478\
    4.77;39212 B14784.78;38298 B14784.79;39231 B14784.80;43930 B14784.81;44198 B14784.82;32165 B14\
    784.83;43840 B14784.128;35279 B14784.85;43948 B14784.86;38298 B14784.87;43930 B14784.88;39231 \
    B14784.89;44198 B14784.129;40971 B14784.145;45116 B14784.92;41576 B14784.93;45234 B14784.94;45\
    167 B14784.95;45247 B14784.96;45247 B14784.97;45288 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1094599) 67108864, degreeTerms% "12545 1;12548 \
    -1;22211 -1;23671 -1;28308 -1;32653 -2;25372 -1;32680 -1;38729 -1;28582 -1;33343 -1;38325 -2;3\
    9212 -2;35279 -1;39231 -1;43948 -2;44198 -2;32207 -1;43840 -1;35265 -1;43930 -1;40980 -1;4511\
    6 -1;45158 -1;45234 -2;41576 -1;45247 -1;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12548 B14784.139;22211 B14784.130;23671 B14784.68;28308 B14784.100;32653 B14784.70;25372 B1478\
    4.146;32680 B14784.72;32653 B14784.102;38729 B14784.74;28582 B14784.117;33343 B14784.76;38325 \
    B14784.104;39212 B14784.78;35279 B14784.119;39231 B14784.80;43948 B14784.106;44198 B14784.82;3\
    2207 B14784.125;43840 B14784.128;38325 B14784.108;43948 B14784.86;35265 B14784.127;43930 B1478\
    4.88;39212 B14784.110;44198 B14784.129;40980 B14784.147;45116 B14784.92;45158 B14784.112;4523\
    4 B14784.94;41576 B14784.148;45247 B14784.96;45234 B14784.114;45288 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1094599) 67108864, degreeTerms% "12545 1;1\
    2548 -1;22211 -1;25372 -1;28308 -1;32653 -2;23671 -1;32680 -1;38729 -1;32207 -1;35265 -1;3\
    8325 -2;39212 -2;43840 -1;43930 -1;43948 -2;44198 -2;28582 -1;35279 -1;33343 -1;39231 -1;4\
    0980 -1;41576 -1;45158 -1;45234 -2;45116 -1;45247 -1;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12548 B14784.139;22211 B14784.130;23671 B14784.68;28308 B14784.100;32653 B14784.70;25372 B1478\
    4.146;32680 B14784.72;32653 B14784.102;38729 B14784.74;28582 B14784.117;33343 B14784.76;38325 \
    B14784.104;39212 B14784.78;35279 B14784.119;39231 B14784.80;43948 B14784.106;44198 B14784.82;3\
    2207 B14784.125;43840 B14784.128;38325 B14784.108;43948 B14784.86;35265 B14784.127;43930 B1478\
    4.88;39212 B14784.110;44198 B14784.129;40980 B14784.147;45116 B14784.92;45158 B14784.112;4523\
    4 B14784.94;41576 B14784.148;45247 B14784.96;45234 B14784.114;45288 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-822425) 67108864, degreeTerms% "12545 1;12547 \
    -1;22190 -1;28281 -1;25372 -1;32680 -2;23671 -1;32653 -1;38729 -1;32165 -1;38298 -2;35279 -1;3\
    9231 -2;43840 -1;43930 -2;43948 -1;44198 -2;28543 -1;35265 -1;33343 -1;39212 -1;40971 -1;4516\
    7 -1;41576 -1;45247 -2;45116 -1;45234 -1;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12547 B14784.139;22190 B14784.67;23671 B14784.68;25372 B14784.69;32653 B14784.70;28281 B14784.\
    71;32680 B14784.72;32680 B14784.73;38729 B14784.74;28543 B14784.75;33343 B14784.76;35265 B1478\
    4.77;39212 B14784.78;38298 B14784.79;39231 B14784.80;43930 B14784.81;44198 B14784.82;32165 B14\
    784.83;43840 B14784.128;35279 B14784.85;43948 B14784.86;38298 B14784.87;43930 B14784.88;39231 \
    B14784.89;44198 B14784.129;40971 B14784.145;45116 B14784.92;41576 B14784.93;45234 B14784.94;45\
    167 B14784.95;45247 B14784.96;45247 B14784.97;45288 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-285469) 16777216, degreeTerms% "12545 1;12546 \
    -1;25856 -1;28543 -1;28582 -1;33343 -1;32207 -1;35265 -1;38325 -1;39212 -1;32165 -1;38298 -1;3\
    5279 -1;39231 -1;43840 -1;43930 -1;43948 -1;44198 -1;37223 -1;40971 -2;40980 -2;45116 -2;4157\
    6 -2;45158 -1;45234 -2;45167 -1;45247 -2;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12546 B14784.139;25856 B14784.116;28543 B14784.75;28582 B14784.117;33343 B14784.76;32207 B1478\
    4.103;35265 B14784.77;38325 B14784.104;39212 B14784.78;32165 B14784.118;38298 B14784.79;35279 \
    B14784.119;39231 B14784.80;43840 B14784.105;43930 B14784.81;43948 B14784.106;44198 B14784.82;3\
    7223 B14784.120;40971 B14784.145;40980 B14784.147;45116 B14784.92;40980 B14784.111;41576 B1478\
    4.93;45158 B14784.112;45234 B14784.94;40971 B14784.122;45167 B14784.95;41576 B14784.148;45247 \
    B14784.96;45116 B14784.149;45247 B14784.97;45234 B14784.114;45288 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12545 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-285469) 16777216, degreeTerms% "12545 1;12546 \
    -1;25856 -1;32165 -1;32207 -1;43840 -1;28582 -1;35279 -1;38325 -1;43948 -1;28543 -1;38298 -1;3\
    5265 -1;43930 -1;33343 -1;39231 -1;39212 -1;44198 -1;37223 -1;40971 -2;40980 -2;45116 -2;4157\
    6 -2;45158 -1;45234 -2;45167 -1;45247 -2;45288 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12546 B14784.139;25856 B14784.116;28543 B14784.75;28582 B14784.117;33343 B14784.76;32207 B1478\
    4.103;35265 B14784.77;38325 B14784.104;39212 B14784.78;32165 B14784.118;38298 B14784.79;35279 \
    B14784.119;39231 B14784.80;43840 B14784.105;43930 B14784.81;43948 B14784.106;44198 B14784.82;3\
    7223 B14784.120;40971 B14784.145;40980 B14784.147;45116 B14784.92;40980 B14784.111;41576 B1478\
    4.93;45158 B14784.112;45234 B14784.94;40971 B14784.122;45167 B14784.95;41576 B14784.148;45247 \
    B14784.96;45116 B14784.149;45247 B14784.97;45234 B14784.114;45288 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-376891) 33554432, degreeTerms% "12549 1;12\
    555 -1;22191 -1;23672 -1;25373 -1;32655 -1;28283 -1;32682 -1;32684 -1;38731 -1;28544 -1;33\
    345 -1;35259 -1;39213 -1;38300 -1;39233 -1;43932 -1;44199 -1;32156 -1;43846 -1;35275 -1;43\
    951 -1;38303 -1;43939 -1;39234 -1;44207 -1;40956 -1;45117 -1;41549 -1;45235 -1;45168 -1;45\
    248 -1;45250 -1;45289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12555 B14784.115;22191 B14784.67;23672 B14784.68;25373 B14784.69;32655 B14784.70;28283 B14784.\
    71;32682 B14784.72;32684 B14784.73;38731 B14784.74;28544 B14784.75;33345 B14784.76;35259 B1478\
    4.77;39213 B14784.78;38300 B14784.79;39233 B14784.80;43932 B14784.81;44199 B14784.82;32156 B14\
    784.83;43846 B14784.128;35275 B14784.85;43951 B14784.86;38303 B14784.87;43939 B14784.88;39234 \
    B14784.89;44207 B14784.129;40956 B14784.145;45117 B14784.92;41549 B14784.93;45235 B14784.94;45\
    168 B14784.95;45248 B14784.96;45250 B14784.97;45289 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1110233) 33554432, degreeTerms% "12549 1;1\
    2554 -1;22212 -1;23672 -1;28309 -1;32655 -1;25379 -1;32682 -1;32662 -1;38731 -1;28583 -1;3\
    3345 -1;38326 -1;39213 -1;35282 -1;39233 -1;43949 -1;44199 -1;32193 -1;43846 -1;38330 -1;4\
    3951 -1;35271 -1;43939 -1;39221 -1;44207 -1;40985 -1;45117 -1;45159 -1;45235 -1;41579 -1;4\
    5248 -1;45240 -1;45289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12554 B14784.115;22212 B14784.130;23672 B14784.68;28309 B14784.100;32655 B14784.70;25379 B1478\
    4.146;32682 B14784.72;32662 B14784.102;38731 B14784.74;28583 B14784.117;33345 B14784.76;38326 \
    B14784.104;39213 B14784.78;35282 B14784.119;39233 B14784.80;43949 B14784.106;44199 B14784.82;3\
    2193 B14784.125;43846 B14784.128;38330 B14784.108;43951 B14784.86;35271 B14784.127;43939 B1478\
    4.88;39221 B14784.110;44207 B14784.129;40985 B14784.147;45117 B14784.92;45159 B14784.112;4523\
    5 B14784.94;41579 B14784.148;45248 B14784.96;45240 B14784.114;45289 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14832


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-748287) 33554432, degreeTerms% "12549 1;12553 -\
    1;22214 -1;25373 -1;28309 -1;32655 -1;23677 -1;32684 -1;32662 -1;38731 -1;32205 -1;35259 -1;38\
    326 -1;39213 -1;43841 -1;43932 -1;43949 -1;44199 -1;28570 -1;35275 -1;38330 -1;43951 -1;33350 \
    -1;39234 -1;39221 -1;44207 -1;40977 -1;41549 -1;45159 -1;45235 -1;45121 -1;45250 -1;45240 -1;4\
    5289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12553 B14784.115;22214 B14784.99;25373 B14784.69;28309 B14784.100;32655 B14784.70;23677 B14784\
    .132;32684 B14784.73;32662 B14784.102;38731 B14784.74;32205 B14784.103;35259 B14784.77;38326 B\
    14784.104;39213 B14784.78;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;28\
    570 B14784.107;35275 B14784.85;38330 B14784.108;43951 B14784.86;33350 B14784.133;39234 B14784.\
    89;39221 B14784.110;44207 B14784.129;40977 B14784.111;41549 B14784.93;45159 B14784.112;45235 B\
    14784.94;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1882379) 67108864, degreeTerms% "12549 1;12\
    552 -1;22197 -1;28283 -1;25379 -1;32682 -1;23677 -1;32684 -1;32662 -1;38731 -1;32173 -1;38\
    300 -1;35282 -1;39233 -1;43841 -1;43932 -1;43949 -1;44199 -1;28547 -1;38303 -1;35271 -1;43\
    939 -1;33350 -1;39234 -1;39221 -1;44207 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;45\
    250 -1;45240 -1;45289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12552 B14784.115;22197 B14784.135;28283 B14784.71;25379 B14784.146;32682 B14784.72;23677 B1478\
    4.132;32684 B14784.73;32662 B14784.102;38731 B14784.74;32173 B14784.118;38300 B14784.79;35282 \
    B14784.119;39233 B14784.80;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;2\
    8547 B14784.126;38303 B14784.87;35271 B14784.127;43939 B14784.88;33350 B14784.133;39234 B14784\
    .89;39221 B14784.110;44207 B14784.129;40974 B14784.142;45168 B14784.95;41579 B14784.148;45248 \
    B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1358699) 67108864, degreeTerms% "12549 1;12\
    551 -1;25857 -1;28544 -1;28583 -1;33345 -1;32205 -1;35259 -1;38326 -1;39213 -1;32173 -1;38\
    300 -1;35282 -1;39233 -1;43841 -1;43932 -1;43949 -1;44199 -1;37213 -1;40956 -1;40985 -1;45\
    117 -1;40977 -1;41549 -1;45159 -1;45235 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;45\
    250 -1;45240 -1;45289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12551 B14784.115;25857 B14784.116;28544 B14784.75;28583 B14784.117;33345 B14784.76;32205 B1478\
    4.103;35259 B14784.77;38326 B14784.104;39213 B14784.78;32173 B14784.118;38300 B14784.79;35282 \
    B14784.119;39233 B14784.80;43841 B14784.105;43932 B14784.81;43949 B14784.106;44199 B14784.82;3\
    7213 B14784.138;40956 B14784.145;40985 B14784.147;45117 B14784.92;40977 B14784.111;41549 B1478\
    4.93;45159 B14784.112;45235 B14784.94;40974 B14784.142;45168 B14784.95;41579 B14784.148;45248 \
    B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12549 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-70877) 4194304, degreeTerms% "12549 1;1255\
    0 -1;25844 -1;32156 -1;32193 -1;43846 -1;28570 -1;35275 -1;38330 -1;43951 -1;28547 -1;3830\
    3 -1;35271 -1;43939 -1;33350 -1;39234 -1;39221 -1;44207 -1;37213 -1;40956 -1;40985 -1;4511\
    7 -1;40977 -1;41549 -1;45159 -1;45235 -1;40974 -1;45168 -1;41579 -1;45248 -1;45121 -1;4525\
    0 -1;45240 -1;45289 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12550 B14784.115;25844 B14784.124;32156 B14784.83;32193 B14784.125;43846 B14784.128;28570 B147\
    84.107;35275 B14784.85;38330 B14784.108;43951 B14784.86;28547 B14784.126;38303 B14784.87;3527\
    1 B14784.127;43939 B14784.88;33350 B14784.133;39234 B14784.89;39221 B14784.110;44207 B14784.12\
    9;37213 B14784.138;40956 B14784.145;40985 B14784.147;45117 B14784.92;40977 B14784.111;41549 B1\
    4784.93;45159 B14784.112;45235 B14784.94;40974 B14784.142;45168 B14784.95;41579 B14784.148;452\
    48 B14784.96;45121 B14784.149;45250 B14784.97;45240 B14784.114;45289 B14784.98"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 \
    -1;22193 -1;23673 -1;25375 -1;32656 -3;28285 -1;38732 -1;28549 -1;33346 -1;35268 -2;39214 -3;3\
    8301 -2;43933 -3;44200 -2;32172 -1;43842 -1;40973 -1;45118 -1;41577 -1;45236 -3;45160 -1;4529\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.\
    71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B1478\
    4.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14\
    784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B\
    14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;4516\
    0 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 \
    -1;22193 -1;23673 -1;28285 -1;32656 -3;25375 -1;38732 -1;28549 -1;33346 -1;38301 -2;39214 -3;3\
    5268 -2;43933 -3;44200 -2;32172 -1;43842 -1;40973 -1;45118 -1;45160 -1;45236 -3;41577 -1;4529\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.\
    71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B1478\
    4.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14\
    784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B\
    14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;4516\
    0 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 \
    -1;22193 -1;25375 -1;28285 -1;32656 -3;23673 -1;38732 -1;32172 -1;35268 -2;38301 -2;39214 -3;4\
    3842 -1;43933 -3;44200 -2;28549 -1;33346 -1;40973 -1;41577 -1;45160 -1;45236 -3;45118 -1;4529\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.\
    71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B1478\
    4.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14\
    784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B\
    14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;4516\
    0 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1026789) 33554432, degreeTerms% "12556 1;12558 \
    -1;22193 -1;28285 -1;25375 -1;32656 -3;23673 -1;38732 -1;32172 -1;38301 -2;35268 -2;39214 -3;4\
    3842 -1;43933 -3;44200 -2;28549 -1;33346 -1;40973 -1;45160 -1;41577 -1;45236 -3;45118 -1;4529\
    0 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12558 B14784.139;22193 B14784.67;23673 B14784.68;25375 B14784.69;32656 B14784.70;28285 B14784.\
    71;32656 B14784.72;32656 B14784.73;38732 B14784.74;28549 B14784.75;33346 B14784.76;35268 B1478\
    4.77;39214 B14784.78;38301 B14784.79;39214 B14784.80;43933 B14784.81;44200 B14784.82;32172 B14\
    784.83;43842 B14784.84;35268 B14784.85;43933 B14784.86;38301 B14784.87;43933 B14784.88;39214 B\
    14784.89;44200 B14784.90;40973 B14784.145;45118 B14784.92;41577 B14784.93;45236 B14784.94;4516\
    0 B14784.95;45236 B14784.96;45236 B14784.97;45290 B14784.98"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-258531) 8388608, degreeTerms% "12556 1;1255\
    7 -1;25858 -1;28549 -2;33346 -1;32172 -2;35268 -2;38301 -2;39214 -2;43842 -1;43933 -2;4420\
    0 -1;37224 -1;40973 -4;45118 -2;41577 -2;45160 -2;45236 -4;45290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12557 B14784.140;25858 B14784.116;28549 B14784.75;28549 B14784.117;33346 B14784.76;32172 B1478\
    4.103;35268 B14784.77;38301 B14784.104;39214 B14784.78;32172 B14784.118;38301 B14784.79;35268 \
    B14784.119;39214 B14784.80;43842 B14784.105;43933 B14784.81;43933 B14784.106;44200 B14784.82;3\
    7224 B14784.120;40973 B14784.145;40973 B14784.147;45118 B14784.92;40973 B14784.111;41577 B1478\
    4.93;45160 B14784.112;45236 B14784.94;40973 B14784.122;45160 B14784.95;41577 B14784.123;45236 \
    B14784.96;45118 B14784.143;45236 B14784.97;45236 B14784.114;45290 B14784.98"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12556 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-258531) 8388608, degreeTerms% "12556 1;1255\
    7 -1;25858 -1;32172 -2;43842 -1;28549 -2;35268 -2;38301 -2;43933 -2;33346 -1;39214 -2;4420\
    0 -1;37224 -1;40973 -4;45118 -2;41577 -2;45160 -2;45236 -4;45290 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12557 B14784.140;25858 B14784.116;28549 B14784.75;28549 B14784.117;33346 B14784.76;32172 B1478\
    4.103;35268 B14784.77;38301 B14784.104;39214 B14784.78;32172 B14784.118;38301 B14784.79;35268 \
    B14784.119;39214 B14784.80;43842 B14784.105;43933 B14784.81;43933 B14784.106;44200 B14784.82;3\
    7224 B14784.120;40973 B14784.145;40973 B14784.147;45118 B14784.92;40973 B14784.111;41577 B1478\
    4.93;45160 B14784.112;45236 B14784.94;40973 B14784.122;45160 B14784.95;41577 B14784.123;45236 \
    B14784.96;45118 B14784.143;45236 B14784.97;45236 B14784.114;45290 B14784.98"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (321487) 67108864, degreeTerms% "12559 1;12565 -\
    1;22194 -1;23674 -1;25378 -1;32658 -1;28286 -1;32673 -1;32686 -1;38734 -1;28550 -1;33348 -1;35\
    273 -1;39216 -1;38302 -1;39223 -1;43934 -1;44201 -1;32168 -1;43845 -1;35281 -1;43953 -1;38306 \
    -1;43937 -1;39238 -1;44206 -1;40975 -1;45119 -1;41581 -1;45237 -1;45163 -1;45242 -1;45251 -1;4\
    5291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12565 B14784.115;22194 B14784.67;23674 B14784.68;25378 B14784.69;32658 B14784.70;28286 B14784.\
    71;32673 B14784.72;32686 B14784.73;38734 B14784.74;28550 B14784.75;33348 B14784.76;35273 B1478\
    4.77;39216 B14784.78;38302 B14784.79;39223 B14784.80;43934 B14784.81;44201 B14784.82;32168 B14\
    784.83;43845 B14784.128;35281 B14784.85;43953 B14784.86;38306 B14784.87;43937 B14784.88;39238 \
    B14784.89;44206 B14784.129;40975 B14784.91;45119 B14784.92;41581 B14784.93;45237 B14784.94;451\
    63 B14784.95;45242 B14784.96;45251 B14784.97;45291 B14784.98"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (407643) 67108864, degreeTerms% "12559 1;12564 -\
    1;22200 -1;23674 -1;28300 -1;32658 -1;25376 -1;32673 -1;32660 -1;38734 -1;28557 -1;33348 -1;38\
    318 -1;39216 -1;35261 -1;39223 -1;43942 -1;44201 -1;32163 -1;43845 -1;38327 -1;43953 -1;35267 \
    -1;43937 -1;39217 -1;44206 -1;40958 -1;45119 -1;45161 -1;45237 -1;41552 -1;45242 -1;45239 -1;4\
    5291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12564 B14784.115;22200 B14784.130;23674 B14784.68;28300 B14784.100;32658 B14784.70;25376 B1478\
    4.146;32673 B14784.72;32660 B14784.102;38734 B14784.74;28557 B14784.117;33348 B14784.76;38318 \
    B14784.104;39216 B14784.78;35261 B14784.119;39223 B14784.80;43942 B14784.106;44201 B14784.82;3\
    2163 B14784.125;43845 B14784.128;38327 B14784.108;43953 B14784.86;35267 B14784.127;43937 B1478\
    4.88;39217 B14784.110;44206 B14784.129;40958 B14784.147;45119 B14784.92;45161 B14784.112;4523\
    7 B14784.94;41552 B14784.123;45242 B14784.96;45239 B14784.114;45291 B14784.98"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1553933) 33554432, degreeTerms% "12559 1;1\
    2563 -1;22215 -1;25378 -1;28300 -1;32658 -1;23676 -1;32686 -1;32660 -1;38734 -1;32208 -1;3\
    5273 -1;38318 -1;39216 -1;43843 -1;43934 -1;43942 -1;44201 -1;28575 -1;35281 -1;38327 -1;4\
    3953 -1;33349 -1;39238 -1;39217 -1;44206 -1;40983 -1;41581 -1;45161 -1;45237 -1;45120 -1;4\
    5251 -1;45239 -1;45291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12563 B14784.115;22215 B14784.99;25378 B14784.69;28300 B14784.100;32658 B14784.70;23676 B14784\
    .132;32686 B14784.73;32660 B14784.102;38734 B14784.74;32208 B14784.103;35273 B14784.77;38318 B\
    14784.104;39216 B14784.78;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;28\
    575 B14784.107;35281 B14784.85;38327 B14784.108;43953 B14784.86;33349 B14784.133;39238 B14784.\
    89;39217 B14784.110;44206 B14784.129;40983 B14784.111;41581 B14784.93;45161 B14784.112;45237 B\
    14784.94;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2893457) 67108864, degreeTerms% "12559 1;1\
    2562 -1;22196 -1;28286 -1;25376 -1;32673 -1;23676 -1;32686 -1;32660 -1;38734 -1;32171 -1;3\
    8302 -1;35261 -1;39223 -1;43843 -1;43934 -1;43942 -1;44201 -1;28546 -1;38306 -1;35267 -1;4\
    3937 -1;33349 -1;39238 -1;39217 -1;44206 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;4\
    5251 -1;45239 -1;45291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12562 B14784.115;22196 B14784.135;28286 B14784.71;25376 B14784.146;32673 B14784.72;23676 B1478\
    4.132;32686 B14784.73;32660 B14784.102;38734 B14784.74;32171 B14784.118;38302 B14784.79;35261 \
    B14784.119;39223 B14784.80;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;2\
    8546 B14784.126;38306 B14784.87;35267 B14784.127;43937 B14784.88;33349 B14784.133;39238 B14784\
    .89;39217 B14784.110;44206 B14784.129;40972 B14784.122;45163 B14784.95;41552 B14784.123;45242 \
    B14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2084483) 67108864, degreeTerms% "12559 1;1\
    2561 -1;25859 -1;28550 -1;28557 -1;33348 -1;32208 -1;35273 -1;38318 -1;39216 -1;32171 -1;3\
    8302 -1;35261 -1;39223 -1;43843 -1;43934 -1;43942 -1;44201 -1;37212 -1;40975 -1;40958 -1;4\
    5119 -1;40983 -1;41581 -1;45161 -1;45237 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;4\
    5251 -1;45239 -1;45291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12561 B14784.115;25859 B14784.116;28550 B14784.75;28557 B14784.117;33348 B14784.76;32208 B1478\
    4.103;35273 B14784.77;38318 B14784.104;39216 B14784.78;32171 B14784.118;38302 B14784.79;35261 \
    B14784.119;39223 B14784.80;43843 B14784.105;43934 B14784.81;43942 B14784.106;44201 B14784.82;3\
    7212 B14784.150;40975 B14784.91;40958 B14784.147;45119 B14784.92;40983 B14784.111;41581 B14784\
    .93;45161 B14784.112;45237 B14784.94;40972 B14784.122;45163 B14784.95;41552 B14784.123;45242 B\
    14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5941, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12559 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-895161) 67108864, degreeTerms% "12559 1;12\
    560 -1;25842 -1;32168 -1;32163 -1;43845 -1;28575 -1;35281 -1;38327 -1;43953 -1;28546 -1;38\
    306 -1;35267 -1;43937 -1;33349 -1;39238 -1;39217 -1;44206 -1;37212 -1;40975 -1;40958 -1;45\
    119 -1;40983 -1;41581 -1;45161 -1;45237 -1;40972 -1;45163 -1;41552 -1;45242 -1;45120 -1;45\
    251 -1;45239 -1;45291 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "12560 B14784.115;25842 B14784.136;32168 B14784.83;32163 B14784.125;43845 B14784.128;28575 B147\
    84.107;35281 B14784.85;38327 B14784.108;43953 B14784.86;28546 B14784.126;38306 B14784.87;3526\
    7 B14784.127;43937 B14784.88;33349 B14784.133;39238 B14784.89;39217 B14784.110;44206 B14784.12\
    9;37212 B14784.150;40975 B14784.91;40958 B14784.147;45119 B14784.92;40983 B14784.111;41581 B14\
    784.93;45161 B14784.112;45237 B14784.94;40972 B14784.122;45163 B14784.95;41552 B14784.123;4524\
    2 B14784.96;45120 B14784.149;45251 B14784.97;45239 B14784.114;45291 B14784.98"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14832
end
end
