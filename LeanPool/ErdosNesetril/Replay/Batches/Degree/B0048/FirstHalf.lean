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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.Extensions
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P006
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.More
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Replay.Keys.P001

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0048 -/
section
/- ENReplay.Batches.Degree.B0048 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3989645) 67108864, degreeTerms% "04330 1;04335 \
    -1;16067 -1;16110 -1;17169 -1;17394 -1;17181 -2;17401 -2;19269 -2;19813 -2;19276 -1;19821 -1;2\
    0900 -1;21049 -1;17485 -1;17575 -1;20284 -1;20560 -1;20291 -2;20568 -2;21198 -2;21312 -2;2120\
    6 -1;21321 -1;21405 -1;21470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04335 P002.0836;16067 P006.2029;16110 P006.2030;17169 P006.2031;17394 P006.2032;17181 P006.203\
    3;17401 P006.2034;19269 P006.2035;19813 P006.2036;17181 P006.2037;17401 P006.2038;19269 P006.2\
    039;19813 P006.2040;19276 P006.2041;19821 P006.2042;20900 P006.2043;21049 P006.2044;17485 P006\
    .2045;17575 P006.2046;20284 P006.2047;20560 P006.2048;20291 P006.2049;20568 P006.2050;21198 P0\
    06.2051;21312 P006.2052;20291 P006.2053;20568 P006.2054;21198 P006.2055;21312 P006.2056;21206 \
    P006.2057;21321 P006.2058;21405 P006.2059;21470 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (6109825659660146707217949073656815)
    4618791444581972995622963851856707584, degreeTerms%
    "04330 1;04334 -1;16091 -1;16110 -1;17323 -1;17394 -1;17330 -2;17401 -2;19729 -2;19813 -2;\
      19737 -1;19821 -1;21028 -1;21049 -1;17543 -1;17575 -1;20464 -1;20560 -1;20472 -2;20568 -\
      2;21277 -2;21312 -2;21283 -1;21321 -1;21436 -1;21470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04334 P002.0836;16091 P006.2061;16110 P006.2030;17323 P006.2062;17394 P006.2032;17330 P006.206\
    3;17401 P006.2034;19729 P006.2064;19813 P006.2036;17330 P006.2065;17401 P006.2038;19729 P006.2\
    066;19813 P006.2040;19737 P006.2067;19821 P006.2042;21028 P006.2068;21049 P006.2044;17543 P006\
    .2069;17575 P006.2046;20464 P006.2070;20560 P006.2048;20472 P006.2071;20568 P006.2050;21277 P0\
    06.2072;21312 P006.2052;20472 P006.2073;20568 P006.2054;21277 P006.2074;21312 P006.2056;21283 \
    P006.2096;21321 P006.2058;21436 P006.2076;21470 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (417109206023609230678638368295106979)
    13856374333745918986868891555570122752, degreeTerms%
    "04330 1;04333 -1;17058 -1;17169 -1;17323 -1;17394 -1;19201 -2;19269 -2;19729 -2;19813 -2;\
      20884 -1;20900 -1;21028 -1;21049 -1;20206 -1;20284 -1;20464 -1;20560 -1;21169 -2;21198 -\
      2;21277 -2;21312 -2;21388 -1;21405 -1;21436 -1;21470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04333 P002.0836;17058 P006.2077;17169 P006.2031;17323 P006.2062;17394 P006.2032;19201 P006.207\
    8;19269 P006.2035;19729 P006.2064;19813 P006.2036;19201 P006.2079;19269 P006.2039;19729 P006.2\
    066;19813 P006.2040;20884 P006.2080;20900 P006.2043;21028 P006.2068;21049 P006.2044;20206 P006\
    .2081;20284 P006.2047;20464 P006.2070;20560 P006.2048;21169 P006.2082;21198 P006.2051;21277 P0\
    06.2072;21312 P006.2052;21169 P006.2083;21198 P006.2055;21277 P006.2074;21312 P006.2056;21388 \
    P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (3238215) 67108864, degreeTerms% "04330 1;04332 -\
    1;17064 -1;17181 -1;17330 -1;17401 -1;19201 -1;19269 -1;19729 -1;19813 -1;19208 -1;19276 -1;19\
    737 -1;19821 -1;20884 -1;20900 -1;21028 -1;21049 -1;20213 -1;20291 -1;20472 -1;20568 -1;21169 \
    -1;21198 -1;21277 -1;21312 -1;21174 -1;21206 -1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;2\
    1470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04332 P006.2085;17064 P006.2086;17181 P006.2033;17330 P006.2063;17401 P006.2034;19201 P006.207\
    8;19269 P006.2035;19729 P006.2064;19813 P006.2036;19208 P006.2087;19276 P006.2041;19737 P006.2\
    067;19821 P006.2042;20884 P006.2080;20900 P006.2043;21028 P006.2068;21049 P006.2044;20213 P006\
    .2088;20291 P006.2049;20472 P006.2071;20568 P006.2050;21169 P006.2082;21198 P006.2051;21277 P0\
    06.2072;21312 P006.2052;21174 P006.2097;21206 P006.2057;21283 P006.2096;21321 P006.2058;21388 \
    P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (3238215) 67108864, degreeTerms% "04330 1;04332 -\
    1;17064 -1;17181 -1;17330 -1;17401 -1;19201 -1;19269 -1;19729 -1;19813 -1;19208 -1;19276 -1;19\
    737 -1;19821 -1;20884 -1;20900 -1;21028 -1;21049 -1;20213 -1;20291 -1;20472 -1;20568 -1;21169 \
    -1;21198 -1;21277 -1;21312 -1;21174 -1;21206 -1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;2\
    1470 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04330 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (454819560095311635407418275688064853)
    13856374333745918986868891555570122752, degreeTerms%
    "04330 1;04331 -1;17453 -1;17485 -1;17543 -1;17575 -1;20206 -1;20284 -1;20464 -1;20560 -1;\
      20213 -2;20291 -2;20472 -2;20568 -2;21169 -2;21198 -2;21277 -2;21312 -2;21174 -1;21206 -\
      1;21283 -1;21321 -1;21388 -1;21405 -1;21436 -1;21470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04331 P002.0836;17453 P006.2090;17485 P006.2045;17543 P006.2069;17575 P006.2046;20206 P006.208\
    1;20284 P006.2047;20464 P006.2070;20560 P006.2048;20213 P006.2088;20291 P006.2049;20472 P006.2\
    071;20568 P006.2050;21169 P006.2082;21198 P006.2051;21277 P006.2072;21312 P006.2052;20213 P006\
    .2091;20291 P006.2053;20472 P006.2073;20568 P006.2054;21169 P006.2083;21198 P006.2055;21277 P0\
    06.2074;21312 P006.2056;21174 P006.2097;21206 P006.2057;21283 P006.2096;21321 P006.2058;21388 \
    P006.2084;21405 P006.2059;21436 P006.2076;21470 P006.2060"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1277449) 67108864, degreeTerms% "01733 1;01736 \
    -1;04341 -1;04461 -1;07735 -1;08089 -1;07807 -2;08122 -2;11141 -2;11550 -2;11188 -1;11587 -1;1\
    1814 -1;11897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01736 P002.0709;04341 P002.0852;04461 P002.0837;07735 P002.0853;08089 P002.0839;07807 P002.085\
    4;08122 P002.0841;11141 P002.0855;11550 P002.0843;07807 P002.0856;08122 P002.0845;11141 P002.0\
    857;11550 P002.0847;11188 P002.0858;11587 P002.0849;11814 P002.0859;11897 P002.0851"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (259287) 33554432, degreeTerms% "01733 1;0173\
    7 -1;04340 -1;04461 -1;07734 -1;08089 -1;07806 -2;08122 -2;11140 -2;11550 -2;11187 -1;1158\
    7 -1;11812 -1;11897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01737 P002.0709;04340 P002.0836;04461 P002.0837;07734 P002.0838;08089 P002.0839;07806 P002.084\
    0;08122 P002.0841;11140 P002.0842;11550 P002.0843;07806 P002.0844;08122 P002.0845;11140 P002.0\
    846;11550 P002.0847;11187 P002.0848;11587 P002.0849;11812 P002.0850;11897 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2584845) 67108864, degreeTerms% "01733 1;01735 \
    -1;07424 -1;07735 -1;07734 -1;08089 -1;10935 -2;11141 -2;11140 -2;11550 -2;11766 -1;11814 -1;1\
    1812 -1;11897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01735 P002.0709;07424 P002.0860;07734 P002.0838;07735 P002.0853;08089 P002.0839;10935 P002.087\
    0;11140 P002.0842;11141 P002.0855;11550 P002.0843;10935 P002.0871;11140 P002.0846;11141 P002.0\
    857;11550 P002.0847;11766 P002.0863;11812 P002.0850;11814 P002.0859;11897 P002.0851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01733 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1688527) 67108864, degreeTerms% "01733 1;01734 \
    -1;07456 -1;07807 -1;07806 -1;08122 -1;10935 -1;11141 -1;11140 -1;11550 -1;10966 -1;11188 -1;1\
    1187 -1;11587 -1;11766 -1;11814 -1;11812 -1;11897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01734 P002.0763;07456 P002.0864;07806 P002.0840;07807 P002.0854;08122 P002.0841;10935 P002.087\
    0;11140 P002.0842;11141 P002.0855;11550 P002.0843;10966 P002.0865;11187 P002.0848;11188 P002.0\
    858;11587 P002.0849;11766 P002.0863;11812 P002.0850;11814 P002.0859;11897 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1688527) 67108864, degreeTerms% "01733 1;0\
    1734 -1;07456 -1;07807 -1;07806 -1;08122 -1;10935 -1;11141 -1;11140 -1;11550 -1;10966 -1;1\
    1188 -1;11187 -1;11587 -1;11766 -1;11814 -1;11812 -1;11897 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-505) 8388608, degreeTerms% "04336 1;04341 \
    -1;16068 -1;16111 -1;17170 -1;17395 -1;17183 -2;17403 -2;19270 -2;19815 -2;19278 -1;19824 \
    -1;20903 -1;21053 -1;17490 -1;17582 -1;20286 -1;20563 -1;20299 -2;20578 -2;21202 -2;21317 \
    -2;21210 -1;21326 -1;21409 -1;21471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04341 P002.0836;16068 P006.2029;16111 P006.2030;17170 P006.2031;17395 P006.2032;17183 P006.203\
    3;17403 P006.2034;19270 P006.2035;19815 P006.2036;17183 P006.2037;17403 P006.2038;19270 P006.2\
    039;19815 P006.2040;19278 P006.2041;19824 P006.2042;20903 P006.2043;21053 P006.2044;17490 P006\
    .2045;17582 P006.2046;20286 P006.2047;20563 P006.2048;20299 P006.2049;20578 P006.2050;21202 P0\
    06.2051;21317 P006.2052;20299 P006.2053;20578 P006.2054;21202 P006.2055;21317 P006.2056;21210 \
    P006.2057;21326 P006.2058;21409 P006.2059;21471 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1271615774199633575663396984521)
    20282409603651670423947251286016, degreeTerms%
    "04336 1;04340 -1;16092 -1;16111 -1;17324 -1;17395 -1;17333 -2;17403 -2;19731 -2;19815 -2;\
      19740 -1;19824 -1;21030 -1;21053 -1;17549 -1;17582 -1;20467 -1;20563 -1;20482 -2;20578 -\
      2;21279 -2;21317 -2;21288 -1;21326 -1;21437 -1;21471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04340 P002.0836;16092 P006.2061;16111 P006.2030;17324 P006.2062;17395 P006.2032;17333 P006.206\
    3;17403 P006.2034;19731 P006.2064;19815 P006.2036;17333 P006.2065;17403 P006.2038;19731 P006.2\
    066;19815 P006.2040;19740 P006.2067;19824 P006.2042;21030 P006.2068;21053 P006.2044;17549 P006\
    .2069;17582 P006.2046;20467 P006.2070;20563 P006.2048;20482 P006.2071;20578 P006.2050;21279 P0\
    06.2072;21317 P006.2052;20482 P006.2073;20578 P006.2054;21279 P006.2074;21317 P006.2056;21288 \
    P006.2075;21326 P006.2058;21437 P006.2076;21471 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (3306471) 67108864, degreeTerms% "04336 1;04339 \
    -1;17059 -1;17170 -1;17324 -1;17395 -1;19202 -2;19270 -2;19731 -2;19815 -2;20885 -1;20903 -1;2\
    1030 -1;21053 -1;20208 -1;20286 -1;20467 -1;20563 -1;21170 -2;21202 -2;21279 -2;21317 -2;2139\
    2 -1;21409 -1;21437 -1;21471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04339 P002.0836;17059 P006.2077;17170 P006.2031;17324 P006.2062;17395 P006.2032;19202 P006.207\
    8;19270 P006.2035;19731 P006.2064;19815 P006.2036;19202 P006.2079;19270 P006.2039;19731 P006.2\
    066;19815 P006.2040;20885 P006.2080;20903 P006.2043;21030 P006.2068;21053 P006.2044;20208 P006\
    .2081;20286 P006.2047;20467 P006.2070;20563 P006.2048;21170 P006.2082;21202 P006.2051;21279 P0\
    06.2072;21317 P006.2052;21170 P006.2083;21202 P006.2055;21279 P006.2074;21317 P006.2056;21392 \
    P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (996409) 16777216, degreeTerms% "04336 1;04338 -\
    1;17066 -1;17183 -1;17333 -1;17403 -1;19202 -1;19270 -1;19731 -1;19815 -1;19210 -1;19278 -1;19\
    740 -1;19824 -1;20885 -1;20903 -1;21030 -1;21053 -1;20221 -1;20299 -1;20482 -1;20578 -1;21170 \
    -1;21202 -1;21279 -1;21317 -1;21178 -1;21210 -1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;2\
    1471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04338 P006.2085;17066 P006.2086;17183 P006.2033;17333 P006.2063;17403 P006.2034;19202 P006.207\
    8;19270 P006.2035;19731 P006.2064;19815 P006.2036;19210 P006.2087;19278 P006.2041;19740 P006.2\
    067;19824 P006.2042;20885 P006.2080;20903 P006.2043;21030 P006.2068;21053 P006.2044;20221 P006\
    .2088;20299 P006.2049;20482 P006.2071;20578 P006.2050;21170 P006.2082;21202 P006.2051;21279 P0\
    06.2072;21317 P006.2052;21178 P006.2089;21210 P006.2057;21288 P006.2075;21326 P006.2058;21392 \
    P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (996409) 16777216, degreeTerms% "04336 1;04338 -\
    1;17066 -1;17183 -1;17333 -1;17403 -1;19202 -1;19270 -1;19731 -1;19815 -1;19210 -1;19278 -1;19\
    740 -1;19824 -1;20885 -1;20903 -1;21030 -1;21053 -1;20221 -1;20299 -1;20482 -1;20578 -1;21170 \
    -1;21202 -1;21279 -1;21317 -1;21178 -1;21210 -1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;2\
    1471 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04336 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (188486555213851571174687228287119827)
    1539597148193990998540987950618902528, degreeTerms%
    "04336 1;04337 -1;17458 -1;17490 -1;17549 -1;17582 -1;20208 -1;20286 -1;20467 -1;20563 -1;\
      20221 -2;20299 -2;20482 -2;20578 -2;21170 -2;21202 -2;21279 -2;21317 -2;21178 -1;21210 -\
      1;21288 -1;21326 -1;21392 -1;21409 -1;21437 -1;21471 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04337 P002.0836;17458 P006.2090;17490 P006.2045;17549 P006.2069;17582 P006.2046;20208 P006.208\
    1;20286 P006.2047;20467 P006.2070;20563 P006.2048;20221 P006.2088;20299 P006.2049;20482 P006.2\
    071;20578 P006.2050;21170 P006.2082;21202 P006.2051;21279 P006.2072;21317 P006.2052;20221 P006\
    .2091;20299 P006.2053;20482 P006.2073;20578 P006.2054;21170 P006.2083;21202 P006.2055;21279 P0\
    06.2074;21317 P006.2056;21178 P006.2089;21210 P006.2057;21288 P006.2075;21326 P006.2058;21392 \
    P006.2084;21409 P006.2059;21437 P006.2076;21471 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-642835) 67108864, degreeTerms% "01745 1;01749 -\
    1;04348 -1;04465 -1;07742 -1;08100 -1;07800 -1;08099 -1;11148 -1;11555 -1;07814 -1;08126 -1;11\
    155 -1;11562 -1;11182 -1;11561 -1;11821 -1;11902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01749 P002.0709;04348 P006.2098;04465 P002.0837;07800 P002.0853;08099 P002.0839;07742 P002.085\
    4;08100 P002.0873;11148 P002.0875;11555 P002.0843;07814 P002.0877;08126 P002.0845;11182 P002.0\
    857;11561 P002.0847;11155 P002.0858;11562 P002.0874;11821 P002.0876;11902 P002.0851"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2220413) 67108864, degreeTerms% "01745 1;01750 \
    -1;04347 -1;04465 -1;07799 -1;08100 -1;07741 -1;08099 -1;11147 -1;11555 -1;07813 -1;08126 -1;1\
    1181 -1;11562 -1;11154 -1;11561 -1;11819 -1;11902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01750 P002.0709;04347 P002.0836;04465 P002.0837;07741 P002.0838;08099 P002.0839;07799 P002.084\
    0;08100 P002.0873;11147 P002.0842;11555 P002.0843;07813 P002.0844;08126 P002.0845;11154 P002.0\
    846;11561 P002.0847;11181 P002.0848;11562 P002.0874;11819 P002.0850;11902 P002.0851"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5609987) 67108864, degreeTerms% "01745 1;01747 \
    -1;07431 -1;07742 -1;07799 -1;08100 -1;10948 -1;11148 -1;11147 -1;11555 -1;10955 -1;11155 -1;1\
    1181 -1;11562 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01747 P002.0709;07431 P006.2099;07799 P002.0840;07742 P002.0854;08100 P002.0873;10948 P002.087\
    0;11147 P002.0842;11148 P002.0875;11555 P002.0843;10955 P002.0878;11181 P002.0848;11155 P002.0\
    858;11562 P002.0874;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (395025) 16777216, degreeTerms% "01745 1;0174\
    8 -1;07430 -1;07800 -1;07741 -1;08099 -1;10948 -1;11148 -1;11147 -1;11555 -1;10954 -1;1118\
    2 -1;11154 -1;11561 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01748 P002.0709;07430 P002.0860;07741 P002.0838;07800 P002.0853;08099 P002.0839;10948 P002.087\
    0;11147 P002.0842;11148 P002.0875;11555 P002.0843;10954 P002.0862;11154 P002.0846;11182 P002.0\
    857;11561 P002.0847;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01745 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-928373) 16777216, degreeTerms% "01745 1;01746 -\
    1;07461 -1;07814 -1;07813 -1;08126 -1;10955 -1;11155 -1;11181 -1;11562 -1;10954 -1;11182 -1;11\
    154 -1;11561 -1;11771 -1;11821 -1;11819 -1;11902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01746 P002.0709;07461 P002.0868;07813 P002.0844;07814 P002.0877;08126 P002.0845;10954 P002.086\
    2;11154 P002.0846;11182 P002.0857;11561 P002.0847;10955 P002.0878;11181 P002.0848;11155 P002.0\
    858;11562 P002.0874;11771 P002.0863;11819 P002.0850;11821 P002.0876;11902 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (345662830398054163275087509229)
    2535301200456458802993406410752, degreeTerms%
    "04342 1;04348 -1;16069 -1;16112 -1;17171 -1;17397 -1;17182 -1;17402 -1;19271 -1;19816 -1;\
      17184 -1;17404 -1;19272 -1;19817 -1;19277 -1;19823 -1;20904 -1;21054 -1;17491 -1;17583 -\
      1;20287 -1;20564 -1;20298 -1;20577 -1;21203 -1;21318 -1;20300 -1;20579 -1;21204 -1;2131\
      9 -1;21209 -1;21325 -1;21410 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04348 P002.0836;16069 P006.2029;16112 P006.2030;17171 P006.2031;17397 P006.2032;17182 P006.203\
    3;17402 P006.2034;19271 P006.2035;19816 P006.2036;17184 P006.2037;17404 P006.2038;19272 P006.2\
    039;19817 P006.2040;19277 P006.2041;19823 P006.2042;20904 P006.2043;21054 P006.2044;17491 P006\
    .2045;17583 P006.2046;20287 P006.2047;20564 P006.2048;20298 P006.2049;20577 P006.2050;21203 P0\
    06.2051;21318 P006.2052;20300 P006.2053;20579 P006.2054;21204 P006.2055;21319 P006.2056;21209 \
    P006.2057;21325 P006.2058;21410 P006.2059;21472 P006.2060"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3754873241410908963894132723917)
    20282409603651670423947251286016, degreeTerms%
    "04342 1;04347 -1;16093 -1;16112 -1;17326 -1;17397 -1;17331 -1;17402 -1;19732 -1;19816 -1;\
      17334 -1;17404 -1;19733 -1;19817 -1;19739 -1;19823 -1;21031 -1;21054 -1;17550 -1;17583 -\
      1;20468 -1;20564 -1;20481 -1;20577 -1;21280 -1;21318 -1;20483 -1;20579 -1;21281 -1;2131\
      9 -1;21287 -1;21325 -1;21438 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04347 P002.0836;16093 P006.2061;16112 P006.2030;17326 P006.2062;17397 P006.2032;17331 P006.206\
    3;17402 P006.2034;19732 P006.2064;19816 P006.2036;17334 P006.2065;17404 P006.2038;19733 P006.2\
    066;19817 P006.2040;19739 P006.2067;19823 P006.2042;21031 P006.2068;21054 P006.2044;17550 P006\
    .2069;17583 P006.2046;20468 P006.2070;20564 P006.2048;20481 P006.2071;20577 P006.2050;21280 P0\
    06.2072;21318 P006.2052;20483 P006.2073;20579 P006.2054;21281 P006.2074;21319 P006.2056;21287 \
    P006.2075;21325 P006.2058;21438 P006.2076;21472 P006.2060"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4573496363417749724989958577)
    277298568799925181577403826176, degreeTerms%
    "04342 1;04346 -1;17060 -1;17171 -1;17326 -1;17397 -1;19203 -1;19271 -1;19732 -1;19816 -1;\
      19204 -1;19272 -1;19733 -1;19817 -1;20886 -1;20904 -1;21031 -1;21054 -1;20209 -1;20287 -\
      1;20468 -1;20564 -1;21171 -1;21203 -1;21280 -1;21318 -1;21172 -1;21204 -1;21281 -1;2131\
      9 -1;21393 -1;21410 -1;21438 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04346 P002.0836;17060 P006.2077;17171 P006.2031;17326 P006.2062;17397 P006.2032;19203 P006.207\
    8;19271 P006.2035;19732 P006.2064;19816 P006.2036;19204 P006.2079;19272 P006.2039;19733 P006.2\
    066;19817 P006.2040;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20209 P006\
    .2081;20287 P006.2047;20468 P006.2070;20564 P006.2048;21171 P006.2082;21203 P006.2051;21280 P0\
    06.2072;21318 P006.2052;21172 P006.2083;21204 P006.2055;21281 P006.2074;21319 P006.2056;21393 \
    P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (10373263) 67108864, degreeTerms% "04342 1;04\
    345 -1;17065 -1;17182 -1;17331 -1;17402 -1;19203 -1;19271 -1;19732 -1;19816 -1;19209 -1;19\
    277 -1;19739 -1;19823 -1;20886 -1;20904 -1;21031 -1;21054 -1;20220 -1;20298 -1;20481 -1;20\
    577 -1;21171 -1;21203 -1;21280 -1;21318 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21\
    410 -1;21438 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04345 P002.0836;17065 P006.2086;17182 P006.2033;17331 P006.2063;17402 P006.2034;19203 P006.207\
    8;19271 P006.2035;19732 P006.2064;19816 P006.2036;19209 P006.2087;19277 P006.2041;19739 P006.2\
    067;19823 P006.2042;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20220 P006\
    .2088;20298 P006.2049;20481 P006.2071;20577 P006.2050;21171 P006.2082;21203 P006.2051;21280 P0\
    06.2072;21318 P006.2052;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 \
    P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1457613) 67108864, degreeTerms% "04342 1;04\
    344 -1;17067 -1;17184 -1;17334 -1;17404 -1;19204 -1;19272 -1;19733 -1;19817 -1;19209 -1;19\
    277 -1;19739 -1;19823 -1;20886 -1;20904 -1;21031 -1;21054 -1;20222 -1;20300 -1;20483 -1;20\
    579 -1;21172 -1;21204 -1;21281 -1;21319 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21\
    410 -1;21438 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04344 P002.0836;17067 P006.2095;17184 P006.2037;17334 P006.2065;17404 P006.2038;19204 P006.207\
    9;19272 P006.2039;19733 P006.2066;19817 P006.2040;19209 P006.2087;19277 P006.2041;19739 P006.2\
    067;19823 P006.2042;20886 P006.2080;20904 P006.2043;21031 P006.2068;21054 P006.2044;20222 P006\
    .2091;20300 P006.2053;20483 P006.2073;20579 P006.2054;21172 P006.2083;21204 P006.2055;21281 P0\
    06.2074;21319 P006.2056;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 \
    P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04342 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (7053075) 67108864, degreeTerms% "04342 1;04\
    343 -1;17459 -1;17491 -1;17550 -1;17583 -1;20209 -1;20287 -1;20468 -1;20564 -1;20220 -1;20\
    298 -1;20481 -1;20577 -1;21171 -1;21203 -1;21280 -1;21318 -1;20222 -1;20300 -1;20483 -1;20\
    579 -1;21172 -1;21204 -1;21281 -1;21319 -1;21177 -1;21209 -1;21287 -1;21325 -1;21393 -1;21\
    410 -1;21438 -1;21472 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04343 P002.0836;17459 P006.2090;17491 P006.2045;17550 P006.2069;17583 P006.2046;20209 P006.208\
    1;20287 P006.2047;20468 P006.2070;20564 P006.2048;20220 P006.2088;20298 P006.2049;20481 P006.2\
    071;20577 P006.2050;21171 P006.2082;21203 P006.2051;21280 P006.2072;21318 P006.2052;20222 P006\
    .2091;20300 P006.2053;20483 P006.2073;20579 P006.2054;21172 P006.2083;21204 P006.2055;21281 P0\
    06.2074;21319 P006.2056;21177 P006.2089;21209 P006.2057;21287 P006.2075;21325 P006.2058;21393 \
    P006.2084;21410 P006.2059;21438 P006.2076;21472 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (354969098155935490093929159086615537)
    8096088876670429979786176401336434688, degreeTerms%
    "04349 1;04353 -1;16070 -1;16113 -1;17186 -3;17406 -3;19280 -3;19826 -3;20905 -1;21055 -1;1748\
    3 -1;17574 -1;20290 -3;20567 -3;21211 -3;21327 -3;21411 -1;21473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04353 P002.0836;16070 P006.2029;16113 P006.2030;17186 P006.2031;17406 P006.2032;17186 P006.203\
    3;17406 P006.2034;19280 P006.2035;19826 P006.2036;17186 P006.2037;17406 P006.2038;19280 P006.2\
    039;19826 P006.2040;19280 P006.2041;19826 P006.2042;20905 P006.2043;21055 P006.2044;17483 P006\
    .2045;17574 P006.2046;20290 P006.2047;20567 P006.2048;20290 P006.2049;20567 P006.2050;21211 P0\
    06.2051;21327 P006.2052;20290 P006.2053;20567 P006.2054;21211 P006.2055;21327 P006.2056;21211 \
    P006.2057;21327 P006.2058;21411 P006.2059;21473 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1441547393899263389073440179465439729)
    12144133315005644969679264602004652032, degreeTerms%
    "04349 1;04352 -1;16095 -1;16113 -1;17336 -3;17406 -3;19742 -3;19826 -3;21032 -1;21055 -1;1754\
    2 -1;17574 -1;20471 -3;20567 -3;21282 -3;21327 -3;21439 -1;21473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04352 P002.0836;16095 P006.2061;16113 P006.2030;17336 P006.2062;17406 P006.2032;17336 P006.206\
    3;17406 P006.2034;19742 P006.2064;19826 P006.2036;17336 P006.2065;17406 P006.2038;19742 P006.2\
    066;19826 P006.2040;19742 P006.2067;19826 P006.2042;21032 P006.2068;21055 P006.2044;17542 P006\
    .2069;17574 P006.2046;20471 P006.2070;20567 P006.2048;20471 P006.2071;20567 P006.2050;21282 P0\
    06.2072;21327 P006.2052;20471 P006.2073;20567 P006.2054;21282 P006.2074;21327 P006.2056;21282 \
    P006.2096;21327 P006.2058;21439 P006.2076;21473 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-353240793669900454136728640965507879)
    12144133315005644969679264602004652032, degreeTerms%
    "04349 1;04351 -1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;\
      20887 -1;20905 -1;21032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -\
      2;21282 -2;21327 -2;21394 -1;21411 -1;21439 -1;21473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04351 P006.2100;17069 P006.2077;17186 P006.2031;17336 P006.2062;17406 P006.2032;19212 P006.207\
    8;19280 P006.2035;19742 P006.2064;19826 P006.2036;19212 P006.2079;19280 P006.2039;19742 P006.2\
    066;19826 P006.2040;20887 P006.2080;20905 P006.2043;21032 P006.2068;21055 P006.2044;20212 P006\
    .2081;20290 P006.2047;20471 P006.2070;20567 P006.2048;21173 P006.2082;21211 P006.2051;21282 P0\
    06.2072;21327 P006.2052;21173 P006.2083;21211 P006.2055;21282 P006.2074;21327 P006.2056;21394 \
    P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-976009) 33554432, degreeTerms% "04349 1;04351 \
    -1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;20887 -1;20905 -1;2\
    1032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -2;21282 -2;21327 -2;2139\
    4 -1;21411 -1;21439 -1;21473 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-976009) 33554432, degreeTerms% "04349 1;04351 -\
    1;17069 -1;17186 -1;17336 -1;17406 -1;19212 -2;19280 -2;19742 -2;19826 -2;20887 -1;20905 -1;21\
    032 -1;21055 -1;20212 -1;20290 -1;20471 -1;20567 -1;21173 -2;21211 -2;21282 -2;21327 -2;21394 \
    -1;21411 -1;21439 -1;21473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04351 P006.2100;17069 P006.2077;17186 P006.2031;17336 P006.2062;17406 P006.2032;19212 P006.207\
    8;19280 P006.2035;19742 P006.2064;19826 P006.2036;19212 P006.2079;19280 P006.2039;19742 P006.2\
    066;19826 P006.2040;20887 P006.2080;20905 P006.2043;21032 P006.2068;21055 P006.2044;20212 P006\
    .2081;20290 P006.2047;20471 P006.2070;20567 P006.2048;21173 P006.2082;21211 P006.2051;21282 P0\
    06.2072;21327 P006.2052;21173 P006.2083;21211 P006.2055;21282 P006.2074;21327 P006.2056;21394 \
    P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04349 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (492537781067700523430589640595588219)
    48576533260022579878717058408018608128, degreeTerms%
    "04349 1;04350 -1;17452 -1;17483 -1;17542 -1;17574 -1;20212 -3;20290 -3;20471 -3;20567 -3;2117\
    3 -3;21211 -3;21282 -3;21327 -3;21394 -1;21411 -1;21439 -1;21473 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04350 P002.0836;17452 P006.2090;17483 P006.2045;17542 P006.2069;17574 P006.2046;20212 P006.208\
    1;20290 P006.2047;20471 P006.2070;20567 P006.2048;20212 P006.2088;20290 P006.2049;20471 P006.2\
    071;20567 P006.2050;21173 P006.2082;21211 P006.2051;21282 P006.2072;21327 P006.2052;20212 P006\
    .2091;20290 P006.2053;20471 P006.2073;20567 P006.2054;21173 P006.2083;21211 P006.2055;21282 P0\
    06.2074;21327 P006.2056;21173 P006.2097;21211 P006.2057;21282 P006.2096;21327 P006.2058;21394 \
    P006.2084;21411 P006.2059;21439 P006.2076;21473 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2193551) 33554432, degreeTerms% "04354 1;04359 -\
    1;16072 -1;16114 -1;17187 -1;17407 -1;17188 -2;17408 -2;19281 -2;19828 -2;19282 -1;19829 -1;20\
    907 -1;21058 -1;17486 -1;17577 -1;20292 -1;20570 -1;20293 -2;20571 -2;21214 -2;21331 -2;21215 \
    -1;21332 -1;21413 -1;21474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04359 P002.0836;16072 P006.2029;16114 P006.2030;17187 P006.2031;17407 P006.2032;17188 P006.203\
    3;17408 P006.2034;19281 P006.2035;19828 P006.2036;17188 P006.2037;17408 P006.2038;19281 P006.2\
    039;19828 P006.2040;19282 P006.2041;19829 P006.2042;20907 P006.2043;21058 P006.2044;17486 P006\
    .2045;17577 P006.2046;20292 P006.2047;20570 P006.2048;20293 P006.2049;20571 P006.2050;21214 P0\
    06.2051;21331 P006.2052;20293 P006.2053;20571 P006.2054;21214 P006.2055;21331 P006.2056;21215 \
    P006.2057;21332 P006.2058;21413 P006.2059;21474 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1622604311043478413995482664891)
    10141204801825835211973625643008, degreeTerms%
    "04354 1;04358 -1;16094 -1;16114 -1;17337 -1;17407 -1;17339 -2;17408 -2;19744 -2;19828 -2;\
      19745 -1;19829 -1;21034 -1;21058 -1;17545 -1;17577 -1;20474 -1;20570 -1;20475 -2;20571 -\
      2;21285 -2;21331 -2;21286 -1;21332 -1;21440 -1;21474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04358 P002.0836;16094 P006.2101;16114 P006.2030;17337 P006.2062;17407 P006.2032;17339 P006.206\
    3;17408 P006.2034;19744 P006.2064;19828 P006.2036;17339 P006.2065;17408 P006.2038;19744 P006.2\
    066;19828 P006.2040;19745 P006.2067;19829 P006.2042;21034 P006.2068;21058 P006.2044;17545 P006\
    .2069;17577 P006.2046;20474 P006.2070;20570 P006.2048;20475 P006.2071;20571 P006.2050;21285 P0\
    06.2072;21331 P006.2052;20475 P006.2073;20571 P006.2054;21285 P006.2074;21331 P006.2056;21286 \
    P006.2096;21332 P006.2058;21440 P006.2076;21474 P006.2060"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (3891940108084637622481107196842707)
    15333501660360662840504121972228096, degreeTerms%
    "04354 1;04357 -1;17070 -1;17187 -1;17337 -1;17407 -1;19213 -2;19281 -2;19744 -2;19828 -2;\
      20888 -1;20907 -1;21034 -1;21058 -1;20214 -1;20292 -1;20474 -1;20570 -1;21175 -2;21214 -\
      2;21285 -2;21331 -2;21396 -1;21413 -1;21440 -1;21474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04357 P002.0836;17070 P006.2077;17187 P006.2031;17337 P006.2062;17407 P006.2032;19213 P006.207\
    8;19281 P006.2035;19744 P006.2064;19828 P006.2036;19213 P006.2079;19281 P006.2039;19744 P006.2\
    066;19828 P006.2040;20888 P006.2080;20907 P006.2043;21034 P006.2068;21058 P006.2044;20214 P006\
    .2081;20292 P006.2047;20474 P006.2070;20570 P006.2048;21175 P006.2082;21214 P006.2051;21285 P0\
    06.2072;21331 P006.2052;21175 P006.2083;21214 P006.2055;21285 P006.2074;21331 P006.2056;21396 \
    P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (4977937) 67108864, degreeTerms% "04354 1;04356 -\
    1;17071 -1;17188 -1;17339 -1;17408 -1;19213 -1;19281 -1;19744 -1;19828 -1;19214 -1;19282 -1;19\
    745 -1;19829 -1;20888 -1;20907 -1;21034 -1;21058 -1;20215 -1;20293 -1;20475 -1;20571 -1;21175 \
    -1;21214 -1;21285 -1;21331 -1;21176 -1;21215 -1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;2\
    1474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04356 P006.2085;17071 P006.2086;17188 P006.2033;17339 P006.2063;17408 P006.2034;19213 P006.207\
    8;19281 P006.2035;19744 P006.2064;19828 P006.2036;19214 P006.2087;19282 P006.2041;19745 P006.2\
    067;19829 P006.2042;20888 P006.2080;20907 P006.2043;21034 P006.2068;21058 P006.2044;20215 P006\
    .2088;20293 P006.2049;20475 P006.2071;20571 P006.2050;21175 P006.2082;21214 P006.2051;21285 P0\
    06.2072;21331 P006.2052;21176 P006.2097;21215 P006.2057;21286 P006.2096;21332 P006.2058;21396 \
    P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (4977937) 67108864, degreeTerms% "04354 1;04356 -\
    1;17071 -1;17188 -1;17339 -1;17408 -1;19213 -1;19281 -1;19744 -1;19828 -1;19214 -1;19282 -1;19\
    745 -1;19829 -1;20888 -1;20907 -1;21034 -1;21058 -1;20215 -1;20293 -1;20475 -1;20571 -1;21175 \
    -1;21214 -1;21285 -1;21331 -1;21176 -1;21215 -1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;2\
    1474 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04354 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (432088541713031138448267079304849)
    7666750830180331420252060986114048, degreeTerms%
    "04354 1;04355 -1;17454 -1;17486 -1;17545 -1;17577 -1;20214 -1;20292 -1;20474 -1;20570 -1;\
      20215 -2;20293 -2;20475 -2;20571 -2;21175 -2;21214 -2;21285 -2;21331 -2;21176 -1;21215 -\
      1;21286 -1;21332 -1;21396 -1;21413 -1;21440 -1;21474 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04355 P002.0836;17454 P006.2090;17486 P006.2045;17545 P006.2069;17577 P006.2046;20214 P006.208\
    1;20292 P006.2047;20474 P006.2070;20570 P006.2048;20215 P006.2088;20293 P006.2049;20475 P006.2\
    071;20571 P006.2050;21175 P006.2082;21214 P006.2051;21285 P006.2072;21331 P006.2052;20215 P006\
    .2091;20293 P006.2053;20475 P006.2073;20571 P006.2054;21175 P006.2083;21214 P006.2055;21285 P0\
    06.2074;21331 P006.2056;21176 P006.2097;21215 P006.2057;21286 P006.2096;21332 P006.2058;21396 \
    P006.2084;21413 P006.2059;21440 P006.2076;21474 P006.2060"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2066049) 33554432, degreeTerms% "01701 1;01704 \
    -1;04365 -1;04451 -1;07827 -1;08071 -1;07847 -2;08111 -2;11202 -2;11530 -2;11235 -1;11581 -1;1\
    1826 -1;11885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01704 P002.0709;04365 P002.0852;04451 P002.0837;07827 P002.0853;08071 P002.0839;07847 P002.085\
    4;08111 P002.0841;11202 P002.0855;11530 P002.0843;07847 P002.0856;08111 P002.0845;11202 P002.0\
    857;11530 P002.0847;11235 P002.0858;11581 P002.0849;11826 P006.2102;11885 P002.0851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1526227) 67108864, degreeTerms% "01701 1;01708 -\
    1;04322 -1;04451 -1;07715 -1;08071 -1;07786 -2;08111 -2;11120 -2;11530 -2;11174 -1;11581 -1;11\
    790 -1;11885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01708 P002.0709;04322 P002.0836;04451 P002.0837;07715 P002.0838;08071 P002.0839;07786 P002.084\
    0;08111 P002.0841;11120 P002.0842;11530 P002.0843;07786 P002.0844;08111 P002.0845;11120 P002.0\
    846;11530 P002.0847;11174 P002.0848;11581 P002.0849;11790 P002.0850;11885 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (166887) 33554432, degreeTerms% "01701 1;01703 -\
    1;07411 -1;07827 -1;07715 -1;08071 -1;10931 -2;11202 -2;11120 -2;11530 -2;11762 -1;11826 -1;11\
    790 -1;11885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01703 P002.0709;07411 P002.0860;07715 P002.0838;07827 P002.0853;08071 P002.0839;10931 P002.087\
    0;11120 P002.0842;11202 P002.0855;11530 P002.0843;10931 P002.0871;11120 P002.0846;11202 P002.0\
    857;11530 P002.0847;11762 P006.2103;11790 P002.0850;11826 P006.2102;11885 P002.0851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01701 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (910283) 67108864, degreeTerms% "01701 1;01702 -\
    1;07443 -1;07847 -1;07786 -1;08111 -1;10931 -1;11202 -1;11120 -1;11530 -1;10960 -1;11235 -1;11\
    174 -1;11581 -1;11762 -1;11826 -1;11790 -1;11885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01702 P002.0763;07443 P002.0864;07786 P002.0840;07847 P002.0854;08111 P002.0841;10931 P002.087\
    0;11120 P002.0842;11202 P002.0855;11530 P002.0843;10960 P002.0865;11174 P002.0848;11235 P002.0\
    858;11581 P002.0849;11762 P006.2103;11790 P002.0850;11826 P006.2102;11885 P002.0851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (910283) 67108864, degreeTerms% "01701 1;01702 -\
    1;07443 -1;07847 -1;07786 -1;08111 -1;10931 -1;11202 -1;11120 -1;11530 -1;10960 -1;11235 -1;11\
    174 -1;11581 -1;11762 -1;11826 -1;11790 -1;11885 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-10960866437855962668275733475)
    10141204801825835211973625643008, degreeTerms%
    "04360 1;04365 -1;16073 -1;16115 -1;17190 -1;17410 -1;17193 -2;17414 -2;19284 -2;19835 -2;\
      19289 -1;19840 -1;20912 -1;21066 -1;17493 -1;17588 -1;20303 -1;20587 -1;20307 -2;20591 -\
      2;21225 -2;21347 -2;21228 -1;21350 -1;21414 -1;21475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04365 P002.0836;16073 P006.2029;16115 P006.2030;17190 P006.2031;17410 P006.2032;17193 P006.203\
    3;17414 P006.2034;19284 P006.2035;19835 P006.2036;17193 P006.2037;17414 P006.2038;19284 P006.2\
    039;19835 P006.2040;19289 P006.2041;19840 P006.2042;20912 P006.2043;21066 P006.2044;17493 P006\
    .2045;17588 P006.2046;20303 P006.2047;20587 P006.2048;20307 P006.2049;20591 P006.2050;21225 P0\
    06.2051;21347 P006.2052;20307 P006.2053;20591 P006.2054;21225 P006.2055;21347 P006.2056;21228 \
    P006.2057;21350 P006.2058;21414 P006.2059;21475 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-395697) 8388608, degreeTerms% "04360 1;04364 -\
    1;16089 -1;16115 -1;17341 -1;17410 -1;17348 -2;17414 -2;19751 -2;19835 -2;19756 -1;19840 -1;21\
    037 -1;21066 -1;17547 -1;17588 -1;20491 -1;20587 -1;20495 -2;20591 -2;21292 -2;21347 -2;21298 \
    -1;21350 -1;21441 -1;21475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04364 P002.0836;16089 P006.2101;16115 P006.2030;17341 P006.2062;17410 P006.2032;17348 P006.206\
    3;17414 P006.2034;19751 P006.2064;19835 P006.2036;17348 P006.2065;17414 P006.2038;19751 P006.2\
    066;19835 P006.2040;19756 P006.2067;19840 P006.2042;21037 P006.2068;21066 P006.2044;17547 P006\
    .2104;17588 P006.2046;20491 P006.2070;20587 P006.2048;20495 P006.2071;20591 P006.2050;21292 P0\
    06.2072;21347 P006.2052;20495 P006.2073;20591 P006.2054;21292 P006.2074;21347 P006.2056;21298 \
    P006.2096;21350 P006.2058;21441 P006.2076;21475 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1671067) 67108864, degreeTerms% "04360 1;04363 \
    -1;17073 -1;17190 -1;17341 -1;17410 -1;19216 -2;19284 -2;19751 -2;19835 -2;20889 -1;20912 -1;2\
    1037 -1;21066 -1;20225 -1;20303 -1;20491 -1;20587 -1;21179 -2;21225 -2;21292 -2;21347 -2;2139\
    7 -1;21414 -1;21441 -1;21475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04363 P002.0836;17073 P006.2077;17190 P006.2031;17341 P006.2062;17410 P006.2032;19216 P006.207\
    8;19284 P006.2035;19751 P006.2064;19835 P006.2036;19216 P006.2079;19284 P006.2039;19751 P006.2\
    066;19835 P006.2040;20889 P006.2080;20912 P006.2043;21037 P006.2068;21066 P006.2044;20225 P006\
    .2081;20303 P006.2047;20491 P006.2070;20587 P006.2048;21179 P006.2082;21225 P006.2051;21292 P0\
    06.2072;21347 P006.2052;21179 P006.2083;21225 P006.2055;21292 P006.2074;21347 P006.2056;21397 \
    P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03104
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (30137) 524288, degreeTerms% "04360 1;04362 -1;17\
    076 -1;17193 -1;17348 -1;17414 -1;19216 -1;19284 -1;19751 -1;19835 -1;19221 -1;19289 -1;19756 \
    -1;19840 -1;20889 -1;20912 -1;21037 -1;21066 -1;20229 -1;20307 -1;20495 -1;20591 -1;21179 -1;2\
    1225 -1;21292 -1;21347 -1;21185 -1;21228 -1;21298 -1;21350 -1;21397 -1;21414 -1;21441 -1;2147\
    5 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04362 P006.2085;17076 P006.2086;17193 P006.2033;17348 P006.2063;17414 P006.2034;19216 P006.207\
    8;19284 P006.2035;19751 P006.2064;19835 P006.2036;19221 P006.2087;19289 P006.2041;19756 P006.2\
    067;19840 P006.2042;20889 P006.2080;20912 P006.2043;21037 P006.2068;21066 P006.2044;20229 P006\
    .2088;20307 P006.2049;20495 P006.2071;20591 P006.2050;21179 P006.2082;21225 P006.2051;21292 P0\
    06.2072;21347 P006.2052;21185 P006.2097;21228 P006.2057;21298 P006.2096;21350 P006.2058;21397 \
    P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At3
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (30137) 524288, degreeTerms% "04360 1;04362 -1;17\
    076 -1;17193 -1;17348 -1;17414 -1;19216 -1;19284 -1;19751 -1;19835 -1;19221 -1;19289 -1;19756 \
    -1;19840 -1;20889 -1;20912 -1;21037 -1;21066 -1;20229 -1;20307 -1;20495 -1;20591 -1;21179 -1;2\
    1225 -1;21292 -1;21347 -1;21185 -1;21228 -1;21298 -1;21350 -1;21397 -1;21414 -1;21441 -1;2147\
    5 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04360 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6476239) 67108864, degreeTerms% "04360 1;04361 \
    -1;17461 -1;17493 -1;17547 -1;17588 -1;20225 -1;20303 -1;20491 -1;20587 -1;20229 -2;20307 -2;2\
    0495 -2;20591 -2;21179 -2;21225 -2;21292 -2;21347 -2;21185 -1;21228 -1;21298 -1;21350 -1;2139\
    7 -1;21414 -1;21441 -1;21475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04361 P002.0836;17461 P006.2090;17493 P006.2045;17547 P006.2104;17588 P006.2046;20225 P006.208\
    1;20303 P006.2047;20491 P006.2070;20587 P006.2048;20229 P006.2088;20307 P006.2049;20495 P006.2\
    071;20591 P006.2050;21179 P006.2082;21225 P006.2051;21292 P006.2072;21347 P006.2052;20229 P006\
    .2091;20307 P006.2053;20495 P006.2073;20591 P006.2054;21179 P006.2083;21225 P006.2055;21292 P0\
    06.2074;21347 P006.2056;21185 P006.2097;21228 P006.2057;21298 P006.2096;21350 P006.2058;21397 \
    P006.2084;21414 P006.2059;21441 P006.2076;21475 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (911723) 67108864, degreeTerms% "01717 1;0172\
    0 -1;04371 -1;04456 -1;07834 -2;08083 -2;11208 -1;11536 -1;07853 -1;08116 -1;11215 -2;1154\
    3 -2;11831 -1;11891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01720 P002.0709;04371 P002.0852;04456 P002.0837;07834 P002.0853;08083 P002.0839;07834 P002.085\
    4;08083 P002.0841;11208 P002.0855;11536 P002.0843;07853 P002.0856;08116 P002.0845;11215 P002.0\
    857;11543 P002.0847;11215 P002.0858;11543 P002.0849;11831 P006.2102;11891 P002.0851"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3144265) 67108864, degreeTerms% "01717 1;01724 \
    -1;04328 -1;04456 -1;07728 -2;08083 -2;11126 -1;11536 -1;07792 -1;08116 -1;11133 -2;11543 -2;1\
    1796 -1;11891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01724 P002.0709;04328 P002.0836;04456 P002.0837;07728 P002.0838;08083 P002.0839;07728 P002.084\
    0;08083 P002.0841;11126 P002.0842;11536 P002.0843;07792 P002.0844;08116 P002.0845;11133 P002.0\
    846;11543 P002.0847;11133 P002.0848;11543 P002.0849;11796 P002.0850;11891 P002.0851"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2782809) 67108864, degreeTerms% "01717 1;01719 -\
    1;07418 -1;07834 -1;07728 -1;08083 -1;10937 -1;11208 -1;11126 -1;11536 -1;10944 -1;11215 -1;11\
    133 -1;11543 -1;11767 -1;11831 -1;11796 -1;11891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01719 P002.0866;07418 P002.0860;07728 P002.0838;07834 P002.0853;08083 P002.0839;10937 P002.086\
    1;11126 P002.0842;11208 P002.0855;11536 P002.0843;10944 P002.0862;11133 P002.0846;11215 P002.0\
    857;11543 P002.0847;11767 P006.2105;11796 P002.0850;11831 P006.2102;11891 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2782809) 67108864, degreeTerms% "01717 1;01719 -\
    1;07418 -1;07834 -1;07728 -1;08083 -1;10937 -1;11208 -1;11126 -1;11536 -1;10944 -1;11215 -1;11\
    133 -1;11543 -1;11767 -1;11831 -1;11796 -1;11891 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01717 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (713137) 33554432, degreeTerms% "01717 1;0171\
    8 -1;07449 -1;07853 -1;07792 -1;08116 -1;10944 -2;11215 -2;11133 -2;11543 -2;11767 -1;1183\
    1 -1;11796 -1;11891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01718 P002.0709;07449 P002.0868;07792 P002.0844;07853 P002.0856;08116 P002.0845;10944 P002.086\
    2;11133 P002.0846;11215 P002.0857;11543 P002.0847;10944 P002.0865;11133 P002.0848;11215 P002.0\
    858;11543 P002.0849;11767 P006.2105;11796 P002.0850;11831 P006.2102;11891 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (159408584671432643575097866852941349)
    6928187166872959493434445777785061376, degreeTerms%
    "04366 1;04371 -1;16074 -1;16116 -1;17191 -2;17412 -2;19285 -1;19836 -1;17194 -1;17415 -1;\
      19286 -2;19837 -2;20913 -1;21067 -1;17494 -1;17589 -1;20304 -2;20588 -2;21226 -1;21348 -\
      1;20308 -1;20592 -1;21227 -2;21349 -2;21415 -1;21476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04371 P002.0836;16074 P006.2029;16116 P006.2030;17191 P006.2031;17412 P006.2032;17191 P006.203\
    3;17412 P006.2034;19285 P006.2035;19836 P006.2036;17194 P006.2037;17415 P006.2038;19286 P006.2\
    039;19837 P006.2040;19286 P006.2041;19837 P006.2042;20913 P006.2043;21067 P006.2044;17494 P006\
    .2045;17589 P006.2046;20304 P006.2047;20588 P006.2048;20304 P006.2049;20588 P006.2050;21226 P0\
    06.2051;21348 P006.2052;20308 P006.2053;20592 P006.2054;21227 P006.2055;21349 P006.2056;21227 \
    P006.2057;21349 P006.2058;21415 P006.2059;21476 P006.2060"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At0
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-672245) 8388608, degreeTerms% "04366 1;0437\
    0 -1;16090 -1;16116 -1;17343 -2;17412 -2;19752 -1;19836 -1;17349 -1;17415 -1;19753 -2;1983\
    7 -2;21038 -1;21067 -1;17548 -1;17589 -1;20492 -2;20588 -2;21293 -1;21348 -1;20496 -1;2059\
    2 -1;21294 -2;21349 -2;21442 -1;21476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04370 P002.0836;16090 P006.2101;16116 P006.2030;17343 P006.2062;17412 P006.2032;17343 P006.206\
    3;17412 P006.2034;19752 P006.2064;19836 P006.2036;17349 P006.2065;17415 P006.2038;19753 P006.2\
    066;19837 P006.2040;19753 P006.2067;19837 P006.2042;21038 P006.2068;21067 P006.2044;17548 P006\
    .2104;17589 P006.2046;20492 P006.2070;20588 P006.2048;20492 P006.2071;20588 P006.2050;21293 P0\
    06.2072;21348 P006.2052;20496 P006.2073;20592 P006.2054;21294 P006.2074;21349 P006.2056;21294 \
    P006.2096;21349 P006.2058;21442 P006.2076;21476 P006.2060"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask254At1
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1515207779562611606965919134529674783)
    13856374333745918986868891555570122752, degreeTerms%
    "04366 1;04369 -1;17074 -1;17191 -1;17343 -1;17412 -1;19217 -1;19285 -1;19752 -1;19836 -1;\
      19218 -1;19286 -1;19753 -1;19837 -1;20890 -1;20913 -1;21038 -1;21067 -1;20226 -1;20304 -\
      1;20492 -1;20588 -1;21180 -1;21226 -1;21293 -1;21348 -1;21181 -1;21227 -1;21294 -1;2134\
      9 -1;21398 -1;21415 -1;21442 -1;21476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04369 P006.2093;17074 P006.2077;17191 P006.2031;17343 P006.2062;17412 P006.2032;19217 P006.207\
    8;19285 P006.2035;19752 P006.2064;19836 P006.2036;19218 P006.2079;19286 P006.2039;19753 P006.2\
    066;19837 P006.2040;20890 P006.2080;20913 P006.2043;21038 P006.2068;21067 P006.2044;20226 P006\
    .2081;20304 P006.2047;20492 P006.2070;20588 P006.2048;21180 P006.2082;21226 P006.2051;21293 P0\
    06.2072;21348 P006.2052;21181 P006.2083;21227 P006.2055;21294 P006.2074;21349 P006.2056;21398 \
    P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (7338423) 67108864, degreeTerms% "04366 1;04\
    369 -1;17074 -1;17191 -1;17343 -1;17412 -1;19217 -1;19285 -1;19752 -1;19836 -1;19218 -1;19\
    286 -1;19753 -1;19837 -1;20890 -1;20913 -1;21038 -1;21067 -1;20226 -1;20304 -1;20492 -1;20\
    588 -1;21180 -1;21226 -1;21293 -1;21348 -1;21181 -1;21227 -1;21294 -1;21349 -1;21398 -1;21\
    415 -1;21442 -1;21476 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1317119) 33554432, degreeTerms% "04366 1;04368 \
    -1;17077 -1;17194 -1;17349 -1;17415 -1;19218 -2;19286 -2;19753 -2;19837 -2;20890 -1;20913 -1;2\
    1038 -1;21067 -1;20230 -1;20308 -1;20496 -1;20592 -1;21181 -2;21227 -2;21294 -2;21349 -2;2139\
    8 -1;21415 -1;21442 -1;21476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04368 P002.0836;17077 P006.2095;17194 P006.2037;17349 P006.2065;17415 P006.2038;19218 P006.207\
    9;19286 P006.2039;19753 P006.2066;19837 P006.2040;19218 P006.2087;19286 P006.2041;19753 P006.2\
    067;19837 P006.2042;20890 P006.2080;20913 P006.2043;21038 P006.2068;21067 P006.2044;20230 P006\
    .2091;20308 P006.2053;20496 P006.2073;20592 P006.2054;21181 P006.2083;21227 P006.2055;21294 P0\
    06.2074;21349 P006.2056;21181 P006.2097;21227 P006.2057;21294 P006.2096;21349 P006.2058;21398 \
    P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04366 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-634319966166968333419605503149252541)
    13856374333745918986868891555570122752, degreeTerms%
    "04366 1;04367 -1;17462 -1;17494 -1;17548 -1;17589 -1;20226 -2;20304 -2;20492 -2;20588 -2;\
      21180 -1;21226 -1;21293 -1;21348 -1;20230 -1;20308 -1;20496 -1;20592 -1;21181 -2;21227 -\
      2;21294 -2;21349 -2;21398 -1;21415 -1;21442 -1;21476 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04367 P002.0836;17462 P006.2090;17494 P006.2045;17548 P006.2104;17589 P006.2046;20226 P006.208\
    1;20304 P006.2047;20492 P006.2070;20588 P006.2048;20226 P006.2088;20304 P006.2049;20492 P006.2\
    071;20588 P006.2050;21180 P006.2082;21226 P006.2051;21293 P006.2072;21348 P006.2052;20230 P006\
    .2091;20308 P006.2053;20496 P006.2073;20592 P006.2054;21181 P006.2083;21227 P006.2055;21294 P0\
    06.2074;21349 P006.2056;21181 P006.2097;21227 P006.2057;21294 P006.2096;21349 P006.2058;21398 \
    P006.2084;21415 P006.2059;21442 P006.2076;21476 P006.2060"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask254At5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1177961) 67108864, degreeTerms% "01755 1;0175\
    7 -1;04376 -1;04468 -1;07872 -3;08140 -3;11261 -3;11610 -3;11836 -1;11907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01757 P002.0769;04376 P002.0905;04468 P002.0881;07872 P002.0898;08140 P002.0883;07872 P002.090\
    6;08140 P002.0885;11261 P002.0900;11610 P002.0887;07872 P002.0907;08140 P002.0889;11261 P002.0\
    902;11610 P002.0891;11261 P002.0908;11610 P002.0893;11836 P002.0904;11907 P002.0895"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-223055) 33554432, degreeTerms% "01755 1;01758 \
    -1;04375 -1;04468 -1;07871 -3;08140 -3;11260 -3;11610 -3;11835 -1;11907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01758 P002.0769;04375 P002.0880;04468 P002.0881;07871 P002.0882;08140 P002.0883;07871 P002.088\
    4;08140 P002.0885;11260 P002.0886;11610 P002.0887;07871 P002.0888;08140 P002.0889;11260 P002.0\
    890;11610 P002.0891;11260 P002.0892;11610 P002.0893;11835 P002.0894;11907 P002.0895"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03120
end
end

/- ENReplay.Batches.Degree.B0049 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01755 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -\
    1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11\
    835 -1;11907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01756 P002.0896;07478 P002.0897;07871 P002.0882;07872 P002.0898;08140 P002.0883;10975 P002.089\
    9;11260 P002.0886;11261 P002.0900;11610 P002.0887;10975 P002.0901;11260 P002.0890;11261 P002.0\
    902;11610 P002.0891;11775 P002.0903;11835 P002.0894;11836 P002.0904;11907 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -\
    1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11\
    835 -1;11907 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-398925) 67108864, degreeTerms% "01755 1;01756 -\
    1;07478 -1;07872 -1;07871 -1;08140 -1;10975 -2;11261 -2;11260 -2;11610 -2;11775 -1;11836 -1;11\
    835 -1;11907 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-161971) 16777216, degreeTerms% "04372 1;04376 -\
    1;16075 -1;16117 -1;17197 -3;17418 -3;19293 -3;19844 -3;20914 -1;21068 -1;17497 -1;17592 -1;20\
    314 -3;20598 -3;21229 -3;21351 -3;21450 -1;21502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04376 P002.0880;16075 P006.2106;16117 P006.2107;17197 P006.2108;17418 P006.2109;17197 P006.211\
    0;17418 P006.2111;19293 P006.2112;19844 P006.2113;17197 P006.2114;17418 P006.2115;19293 P006.2\
    116;19844 P006.2117;19293 P006.2118;19844 P006.2119;20914 P006.2120;21068 P006.2121;17497 P006\
    .2122;17592 P006.2123;20314 P006.2124;20598 P006.2125;20314 P006.2126;20598 P006.2127;21229 P0\
    06.2128;21351 P006.2129;20314 P006.2130;20598 P006.2131;21229 P006.2132;21351 P006.2133;21229 \
    P006.2134;21351 P006.2135;21450 P006.2136;21502 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (336185) 67108864, degreeTerms% "04372 1;0437\
    5 -1;16097 -1;16117 -1;17352 -3;17418 -3;19760 -3;19844 -3;21041 -1;21068 -1;17553 -1;1759\
    2 -1;20502 -3;20598 -3;21300 -3;21351 -3;21477 -1;21502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04375 P002.0880;16097 P006.2138;16117 P006.2107;17352 P006.2139;17418 P006.2109;17352 P006.214\
    0;17418 P006.2111;19760 P006.2141;19844 P006.2113;17352 P006.2142;17418 P006.2115;19760 P006.2\
    143;19844 P006.2117;19760 P006.2144;19844 P006.2119;21041 P006.2145;21068 P006.2121;17553 P006\
    .2146;17592 P006.2123;20502 P006.2147;20598 P006.2125;20502 P006.2148;20598 P006.2127;21300 P0\
    06.2149;21351 P006.2129;20502 P006.2150;20598 P006.2131;21300 P006.2151;21351 P006.2133;21300 \
    P006.2152;21351 P006.2135;21477 P006.2153;21502 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -\
    1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21\
    041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 \
    -1;21450 -1;21477 -1;21502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04374 P006.2154;17080 P006.2155;17197 P006.2108;17352 P006.2139;17418 P006.2109;19225 P006.215\
    6;19293 P006.2112;19760 P006.2141;19844 P006.2113;19225 P006.2157;19293 P006.2116;19760 P006.2\
    143;19844 P006.2117;20893 P006.2158;20914 P006.2120;21041 P006.2145;21068 P006.2121;20236 P006\
    .2159;20314 P006.2124;20502 P006.2147;20598 P006.2125;21187 P006.2160;21229 P006.2128;21300 P0\
    06.2149;21351 P006.2129;21187 P006.2161;21229 P006.2132;21300 P006.2151;21351 P006.2133;21416 \
    P006.2162;21450 P006.2136;21477 P006.2153;21502 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -\
    1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21\
    041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 \
    -1;21450 -1;21477 -1;21502 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-186893) 67108864, degreeTerms% "04372 1;04374 -\
    1;17080 -1;17197 -1;17352 -1;17418 -1;19225 -2;19293 -2;19760 -2;19844 -2;20893 -1;20914 -1;21\
    041 -1;21068 -1;20236 -1;20314 -1;20502 -1;20598 -1;21187 -2;21229 -2;21300 -2;21351 -2;21416 \
    -1;21450 -1;21477 -1;21502 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04372 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-180303) 33554432, degreeTerms% "04372 1;04373 -\
    1;17465 -1;17497 -1;17553 -1;17592 -1;20236 -3;20314 -3;20502 -3;20598 -3;21187 -3;21229 -3;21\
    300 -3;21351 -3;21416 -1;21450 -1;21477 -1;21502 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04373 P002.0880;17465 P006.2163;17497 P006.2122;17553 P006.2146;17592 P006.2123;20236 P006.215\
    9;20314 P006.2124;20502 P006.2147;20598 P006.2125;20236 P006.2164;20314 P006.2126;20502 P006.2\
    148;20598 P006.2127;21187 P006.2160;21229 P006.2128;21300 P006.2149;21351 P006.2129;20236 P006\
    .2165;20314 P006.2130;20502 P006.2150;20598 P006.2131;21187 P006.2161;21229 P006.2132;21300 P0\
    06.2151;21351 P006.2133;21187 P006.2166;21229 P006.2134;21300 P006.2152;21351 P006.2135;21416 \
    P006.2162;21450 P006.2136;21477 P006.2153;21502 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (17061) 8388608, degreeTerms% "01770 1;01774 -1;0\
    4382 -1;04473 -1;07878 -1;08146 -1;07891 -2;08152 -2;11274 -2;11623 -2;11280 -1;11629 -1;1184\
    6 -1;11917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01774 P002.0769;04382 P002.0880;04473 P002.0881;07878 P002.0882;08146 P002.0883;07891 P002.088\
    4;08152 P002.0885;11274 P002.0886;11623 P002.0887;07891 P002.0888;08152 P002.0889;11274 P002.0\
    890;11623 P002.0891;11280 P002.0892;11629 P002.0893;11846 P002.0894;11917 P002.0895"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-170279) 33554432, degreeTerms% "01770 1;01773 \
    -1;04392 -1;04473 -1;07896 -1;08146 -1;07903 -2;08152 -2;11286 -2;11623 -2;11292 -1;11629 -1;1\
    1851 -1;11917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01773 P002.0769;04392 P002.0905;04473 P002.0881;07896 P002.0898;08146 P002.0883;07903 P002.090\
    6;08152 P002.0885;11286 P002.0900;11623 P002.0887;07903 P002.0907;08152 P002.0889;11286 P002.0\
    902;11623 P002.0891;11292 P002.0908;11629 P002.0893;11851 P002.0904;11917 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (76153) 33554432, degreeTerms% "01770 1;0177\
    2 -1;07484 -1;07878 -1;07896 -1;08146 -1;10982 -2;11274 -2;11286 -2;11623 -2;11781 -1;1184\
    6 -1;11851 -1;11917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01772 P002.0769;07484 P002.0897;07878 P002.0882;07896 P002.0898;08146 P002.0883;10982 P002.089\
    9;11274 P002.0886;11286 P002.0900;11623 P002.0887;10982 P002.0901;11274 P002.0890;11286 P002.0\
    902;11623 P002.0891;11781 P002.0903;11846 P002.0894;11851 P002.0904;11917 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01770 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-172475) 16777216, degreeTerms% "01770 1;01771 \
    -1;07491 -1;07891 -1;07903 -1;08152 -1;10982 -1;11274 -1;11286 -1;11623 -1;10988 -1;11280 -1;1\
    1292 -1;11629 -1;11781 -1;11846 -1;11851 -1;11917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01771 P002.0909;07491 P002.0910;07891 P002.0884;07903 P002.0906;08152 P002.0885;10982 P002.089\
    9;11274 P002.0886;11286 P002.0900;11623 P002.0887;10988 P002.0911;11280 P002.0892;11292 P002.0\
    908;11629 P002.0893;11781 P002.0903;11846 P002.0894;11851 P002.0904;11917 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-172475) 16777216, degreeTerms% "01770 1;01771 \
    -1;07491 -1;07891 -1;07903 -1;08152 -1;10982 -1;11274 -1;11286 -1;11623 -1;10988 -1;11280 -1;1\
    1292 -1;11629 -1;11781 -1;11846 -1;11851 -1;11917 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-568861) 33554432, degreeTerms% "04377 1;04382 \
    -1;16076 -1;16118 -1;17198 -1;17419 -1;17200 -2;17420 -2;19295 -2;19846 -2;19296 -1;19847 -1;2\
    0916 -1;21070 -1;17499 -1;17595 -1;20316 -1;20600 -1;20318 -2;20602 -2;21231 -2;21353 -2;2123\
    3 -1;21355 -1;21451 -1;21503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04382 P002.0880;16076 P006.2106;16118 P006.2107;17198 P006.2108;17419 P006.2109;17200 P006.211\
    0;17420 P006.2111;19295 P006.2112;19846 P006.2113;17200 P006.2114;17420 P006.2115;19295 P006.2\
    116;19846 P006.2117;19296 P006.2118;19847 P006.2119;20916 P006.2120;21070 P006.2121;17499 P006\
    .2122;17595 P006.2123;20316 P006.2124;20600 P006.2125;20318 P006.2126;20602 P006.2127;21231 P0\
    06.2128;21353 P006.2129;20318 P006.2130;20602 P006.2131;21231 P006.2132;21353 P006.2133;21233 \
    P006.2134;21355 P006.2135;21451 P006.2136;21503 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-151897) 16777216, degreeTerms% "04377 1;04381 \
    -1;16098 -1;16118 -1;17353 -1;17419 -1;17354 -2;17420 -2;19761 -2;19846 -2;19762 -1;19847 -1;2\
    1042 -1;21070 -1;17555 -1;17595 -1;20503 -1;20600 -1;20505 -2;20602 -2;21301 -2;21353 -2;2130\
    3 -1;21355 -1;21478 -1;21503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04381 P002.0880;16098 P006.2138;16118 P006.2107;17353 P006.2139;17419 P006.2109;17354 P006.214\
    0;17420 P006.2111;19761 P006.2141;19846 P006.2113;17354 P006.2142;17420 P006.2115;19761 P006.2\
    143;19846 P006.2117;19762 P006.2144;19847 P006.2119;21042 P006.2145;21070 P006.2121;17555 P006\
    .2146;17595 P006.2123;20503 P006.2147;20600 P006.2125;20505 P006.2148;20602 P006.2127;21301 P0\
    06.2149;21353 P006.2129;20505 P006.2150;20602 P006.2131;21301 P006.2151;21353 P006.2133;21303 \
    P006.2152;21355 P006.2135;21478 P006.2153;21503 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-223223) 33554432, degreeTerms% "04377 1;04380 -\
    1;17081 -1;17198 -1;17353 -1;17419 -1;19226 -2;19295 -2;19761 -2;19846 -2;20894 -1;20916 -1;21\
    042 -1;21070 -1;20237 -1;20316 -1;20503 -1;20600 -1;21188 -2;21231 -2;21301 -2;21353 -2;21417 \
    -1;21451 -1;21478 -1;21503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04380 P002.0880;17081 P006.2155;17198 P006.2108;17353 P006.2139;17419 P006.2109;19226 P006.215\
    6;19295 P006.2112;19761 P006.2141;19846 P006.2113;19226 P006.2157;19295 P006.2116;19761 P006.2\
    143;19846 P006.2117;20894 P006.2158;20916 P006.2120;21042 P006.2145;21070 P006.2121;20237 P006\
    .2159;20316 P006.2124;20503 P006.2147;20600 P006.2125;21188 P006.2160;21231 P006.2128;21301 P0\
    06.2149;21353 P006.2129;21188 P006.2161;21231 P006.2132;21301 P006.2151;21353 P006.2133;21417 \
    P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-291787) 16777216, degreeTerms% "04377 1;04379 -\
    1;17082 -1;17200 -1;17354 -1;17420 -1;19226 -1;19295 -1;19761 -1;19846 -1;19227 -1;19296 -1;19\
    762 -1;19847 -1;20894 -1;20916 -1;21042 -1;21070 -1;20239 -1;20318 -1;20505 -1;20602 -1;21188 \
    -1;21231 -1;21301 -1;21353 -1;21190 -1;21233 -1;21303 -1;21355 -1;21417 -1;21451 -1;21478 -1;2\
    1503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04379 P006.2167;17082 P006.2168;17200 P006.2110;17354 P006.2140;17420 P006.2111;19226 P006.215\
    6;19295 P006.2112;19761 P006.2141;19846 P006.2113;19227 P006.2169;19296 P006.2118;19762 P006.2\
    144;19847 P006.2119;20894 P006.2158;20916 P006.2120;21042 P006.2145;21070 P006.2121;20239 P006\
    .2164;20318 P006.2126;20505 P006.2148;20602 P006.2127;21188 P006.2160;21231 P006.2128;21301 P0\
    06.2149;21353 P006.2129;21190 P006.2166;21233 P006.2134;21303 P006.2152;21355 P006.2135;21417 \
    P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-291787) 16777216, degreeTerms% "04377 1;04379 -\
    1;17082 -1;17200 -1;17354 -1;17420 -1;19226 -1;19295 -1;19761 -1;19846 -1;19227 -1;19296 -1;19\
    762 -1;19847 -1;20894 -1;20916 -1;21042 -1;21070 -1;20239 -1;20318 -1;20505 -1;20602 -1;21188 \
    -1;21231 -1;21301 -1;21353 -1;21190 -1;21233 -1;21303 -1;21355 -1;21417 -1;21451 -1;21478 -1;2\
    1503 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04377 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-43391) 8388608, degreeTerms% "04377 1;0437\
    8 -1;17467 -1;17499 -1;17555 -1;17595 -1;20237 -1;20316 -1;20503 -1;20600 -1;20239 -2;2031\
    8 -2;20505 -2;20602 -2;21188 -2;21231 -2;21301 -2;21353 -2;21190 -1;21233 -1;21303 -1;2135\
    5 -1;21417 -1;21451 -1;21478 -1;21503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04378 P002.0880;17467 P006.2163;17499 P006.2122;17555 P006.2146;17595 P006.2123;20237 P006.215\
    9;20316 P006.2124;20503 P006.2147;20600 P006.2125;20239 P006.2164;20318 P006.2126;20505 P006.2\
    148;20602 P006.2127;21188 P006.2160;21231 P006.2128;21301 P006.2149;21353 P006.2129;20239 P006\
    .2165;20318 P006.2130;20505 P006.2150;20602 P006.2131;21188 P006.2161;21231 P006.2132;21301 P0\
    06.2151;21353 P006.2133;21190 P006.2166;21233 P006.2134;21303 P006.2152;21355 P006.2135;21417 \
    P006.2162;21451 P006.2136;21478 P006.2153;21503 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (521057) 67108864, degreeTerms% "04383 1;0438\
    7 -1;16077 -1;16119 -1;17201 -3;17421 -3;19297 -3;19848 -3;20917 -1;21071 -1;17498 -1;1759\
    4 -1;20317 -3;20601 -3;21232 -3;21354 -3;21452 -1;21504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04387 P002.0880;16077 P006.2106;16119 P006.2107;17201 P006.2108;17421 P006.2109;17201 P006.211\
    0;17421 P006.2111;19297 P006.2112;19848 P006.2113;17201 P006.2114;17421 P006.2115;19297 P006.2\
    116;19848 P006.2117;19297 P006.2118;19848 P006.2119;20917 P006.2120;21071 P006.2121;17498 P006\
    .2122;17594 P006.2123;20317 P006.2124;20601 P006.2125;20317 P006.2126;20601 P006.2127;21232 P0\
    06.2128;21354 P006.2129;20317 P006.2130;20601 P006.2131;21232 P006.2132;21354 P006.2133;21232 \
    P006.2134;21354 P006.2135;21452 P006.2136;21504 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-194851) 33554432, degreeTerms% "04383 1;04386 -\
    1;16099 -1;16119 -1;17355 -3;17421 -3;19763 -3;19848 -3;21043 -1;21071 -1;17554 -1;17594 -1;20\
    504 -3;20601 -3;21302 -3;21354 -3;21479 -1;21504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04386 P002.0880;16099 P006.2138;16119 P006.2107;17355 P006.2139;17421 P006.2109;17355 P006.214\
    0;17421 P006.2111;19763 P006.2141;19848 P006.2113;17355 P006.2142;17421 P006.2115;19763 P006.2\
    143;19848 P006.2117;19763 P006.2144;19848 P006.2119;21043 P006.2145;21071 P006.2121;17554 P006\
    .2146;17594 P006.2123;20504 P006.2147;20601 P006.2125;20504 P006.2148;20601 P006.2127;21302 P0\
    06.2149;21354 P006.2129;20504 P006.2150;20601 P006.2131;21302 P006.2151;21354 P006.2133;21302 \
    P006.2152;21354 P006.2135;21479 P006.2153;21504 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;0438\
    5 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;2091\
    7 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;2135\
    4 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04385 P006.2154;17083 P006.2155;17201 P006.2108;17355 P006.2139;17421 P006.2109;19228 P006.215\
    6;19297 P006.2112;19763 P006.2141;19848 P006.2113;19228 P006.2157;19297 P006.2116;19763 P006.2\
    143;19848 P006.2117;20895 P006.2158;20917 P006.2120;21043 P006.2145;21071 P006.2121;20238 P006\
    .2159;20317 P006.2124;20504 P006.2147;20601 P006.2125;21189 P006.2160;21232 P006.2128;21302 P0\
    06.2149;21354 P006.2129;21189 P006.2161;21232 P006.2132;21302 P006.2151;21354 P006.2133;21418 \
    P006.2162;21452 P006.2136;21479 P006.2153;21504 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;0438\
    5 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;2091\
    7 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;2135\
    4 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (146245) 67108864, degreeTerms% "04383 1;0438\
    5 -1;17083 -1;17201 -1;17355 -1;17421 -1;19228 -2;19297 -2;19763 -2;19848 -2;20895 -1;2091\
    7 -1;21043 -1;21071 -1;20238 -1;20317 -1;20504 -1;20601 -1;21189 -2;21232 -2;21302 -2;2135\
    4 -2;21418 -1;21452 -1;21479 -1;21504 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04383 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-118843) 16777216, degreeTerms% "04383 1;04384 -\
    1;17466 -1;17498 -1;17554 -1;17594 -1;20238 -3;20317 -3;20504 -3;20601 -3;21189 -3;21232 -3;21\
    302 -3;21354 -3;21418 -1;21452 -1;21479 -1;21504 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04384 P002.0880;17466 P006.2163;17498 P006.2122;17554 P006.2146;17594 P006.2123;20238 P006.215\
    9;20317 P006.2124;20504 P006.2147;20601 P006.2125;20238 P006.2164;20317 P006.2126;20504 P006.2\
    148;20601 P006.2127;21189 P006.2160;21232 P006.2128;21302 P006.2149;21354 P006.2129;20238 P006\
    .2165;20317 P006.2130;20504 P006.2150;20601 P006.2131;21189 P006.2161;21232 P006.2132;21302 P0\
    06.2151;21354 P006.2133;21189 P006.2166;21232 P006.2134;21302 P006.2152;21354 P006.2135;21418 \
    P006.2162;21452 P006.2136;21479 P006.2153;21504 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1039313) 67108864, degreeTerms% "01766 1;0\
    1769 -1;04393 -1;04472 -1;07897 -1;08145 -1;07904 -2;08151 -2;11287 -2;11622 -2;11293 -1;1\
    1628 -1;11852 -1;11916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01769 P002.0769;04393 P002.0905;04472 P002.0881;07897 P002.0898;08145 P002.0883;07904 P002.090\
    6;08151 P002.0885;11287 P002.0900;11622 P002.0887;07904 P002.0907;08151 P002.0889;11287 P002.0\
    902;11622 P002.0891;11293 P002.0908;11628 P002.0893;11852 P002.0904;11916 P002.0895"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-997805) 67108864, degreeTerms% "01766 1;01773 \
    -1;04381 -1;04472 -1;07877 -1;08145 -1;07890 -2;08151 -2;11273 -2;11622 -2;11279 -1;11628 -1;1\
    1845 -1;11916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01773 P002.0769;04381 P002.0880;04472 P002.0881;07877 P002.0882;08145 P002.0883;07890 P002.088\
    4;08151 P002.0885;11273 P002.0886;11622 P002.0887;07890 P002.0888;08151 P002.0889;11273 P002.0\
    890;11622 P002.0891;11279 P002.0892;11628 P002.0893;11845 P002.0894;11916 P002.0895"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-824289) 67108864, degreeTerms% "01766 1;01768 \
    -1;07483 -1;07897 -1;07877 -1;08145 -1;10981 -2;11287 -2;11273 -2;11622 -2;11780 -1;11852 -1;1\
    1845 -1;11916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01768 P002.0769;07483 P002.0897;07877 P002.0882;07897 P002.0898;08145 P002.0883;10981 P002.089\
    9;11273 P002.0886;11287 P002.0900;11622 P002.0887;10981 P002.0901;11273 P002.0890;11287 P002.0\
    902;11622 P002.0891;11780 P002.0903;11845 P002.0894;11852 P002.0904;11916 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 1), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01766 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-641107) 67108864, degreeTerms% "01766 1;01767 \
    -1;07490 -1;07904 -1;07890 -1;08151 -1;10981 -1;11287 -1;11273 -1;11622 -1;10987 -1;11293 -1;1\
    1279 -1;11628 -1;11780 -1;11852 -1;11845 -1;11916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01767 P002.0909;07490 P002.0910;07890 P002.0884;07904 P002.0906;08151 P002.0885;10981 P002.089\
    9;11273 P002.0886;11287 P002.0900;11622 P002.0887;10987 P002.0911;11279 P002.0892;11293 P002.0\
    908;11628 P002.0893;11780 P002.0903;11845 P002.0894;11852 P002.0904;11916 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-641107) 67108864, degreeTerms% "01766 1;01767 \
    -1;07490 -1;07904 -1;07890 -1;08151 -1;10981 -1;11287 -1;11273 -1;11622 -1;10987 -1;11293 -1;1\
    1279 -1;11628 -1;11780 -1;11852 -1;11845 -1;11916 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-81847) 8388608, degreeTerms% "04388 1;0439\
    3 -1;16078 -1;16120 -1;17202 -1;17422 -1;17203 -2;17423 -2;19298 -2;19850 -2;19299 -1;1985\
    1 -1;20918 -1;21073 -1;17500 -1;17597 -1;20319 -1;20604 -1;20320 -2;20605 -2;21234 -2;2135\
    7 -2;21235 -1;21358 -1;21455 -1;21508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04393 P002.0880;16078 P006.2106;16120 P006.2107;17202 P006.2108;17422 P006.2109;17203 P006.211\
    0;17423 P006.2111;19298 P006.2112;19850 P006.2113;17203 P006.2114;17423 P006.2115;19298 P006.2\
    116;19850 P006.2117;19299 P006.2118;19851 P006.2119;20918 P006.2120;21073 P006.2121;17500 P006\
    .2122;17597 P006.2123;20319 P006.2124;20604 P006.2125;20320 P006.2126;20605 P006.2127;21234 P0\
    06.2128;21357 P006.2129;20320 P006.2130;20605 P006.2131;21234 P006.2132;21357 P006.2133;21235 \
    P006.2134;21358 P006.2135;21455 P006.2136;21508 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (188161) 33554432, degreeTerms% "04388 1;0439\
    2 -1;16098 -1;16120 -1;17356 -1;17422 -1;17358 -2;17423 -2;19765 -2;19850 -2;19766 -1;1985\
    1 -1;21045 -1;21073 -1;17555 -1;17597 -1;20507 -1;20604 -1;20508 -2;20605 -2;21305 -2;2135\
    7 -2;21306 -1;21358 -1;21483 -1;21508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04392 P002.0880;16098 P006.2170;16120 P006.2107;17356 P006.2139;17422 P006.2109;17358 P006.214\
    0;17423 P006.2111;19765 P006.2141;19850 P006.2113;17358 P006.2142;17423 P006.2115;19765 P006.2\
    143;19850 P006.2117;19766 P006.2144;19851 P006.2119;21045 P006.2145;21073 P006.2121;17555 P006\
    .2171;17597 P006.2123;20507 P006.2147;20604 P006.2125;20508 P006.2148;20605 P006.2127;21305 P0\
    06.2149;21357 P006.2129;20508 P006.2150;20605 P006.2131;21305 P006.2151;21357 P006.2133;21306 \
    P006.2152;21358 P006.2135;21483 P006.2153;21508 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-113085) 67108864, degreeTerms% "04388 1;04391 -\
    1;17084 -1;17202 -1;17356 -1;17422 -1;19229 -2;19298 -2;19765 -2;19850 -2;20896 -1;20918 -1;21\
    045 -1;21073 -1;20240 -1;20319 -1;20507 -1;20604 -1;21191 -2;21234 -2;21305 -2;21357 -2;21421 \
    -1;21455 -1;21483 -1;21508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04391 P002.0880;17084 P006.2155;17202 P006.2108;17356 P006.2139;17422 P006.2109;19229 P006.215\
    6;19298 P006.2112;19765 P006.2141;19850 P006.2113;19229 P006.2157;19298 P006.2116;19765 P006.2\
    143;19850 P006.2117;20896 P006.2158;20918 P006.2120;21045 P006.2145;21073 P006.2121;20240 P006\
    .2159;20319 P006.2124;20507 P006.2147;20604 P006.2125;21191 P006.2160;21234 P006.2128;21305 P0\
    06.2149;21357 P006.2129;21191 P006.2161;21234 P006.2132;21305 P006.2151;21357 P006.2133;21421 \
    P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-66471) 67108864, degreeTerms% "04388 1;0439\
    0 -1;17085 -1;17203 -1;17358 -1;17423 -1;19229 -1;19298 -1;19765 -1;19850 -1;19230 -1;1929\
    9 -1;19766 -1;19851 -1;20896 -1;20918 -1;21045 -1;21073 -1;20241 -1;20320 -1;20508 -1;2060\
    5 -1;21191 -1;21234 -1;21305 -1;21357 -1;21192 -1;21235 -1;21306 -1;21358 -1;21421 -1;2145\
    5 -1;21483 -1;21508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04390 P006.2167;17085 P006.2168;17203 P006.2110;17358 P006.2140;17423 P006.2111;19229 P006.215\
    6;19298 P006.2112;19765 P006.2141;19850 P006.2113;19230 P006.2169;19299 P006.2118;19766 P006.2\
    144;19851 P006.2119;20896 P006.2158;20918 P006.2120;21045 P006.2145;21073 P006.2121;20241 P006\
    .2164;20320 P006.2126;20508 P006.2148;20605 P006.2127;21191 P006.2160;21234 P006.2128;21305 P0\
    06.2149;21357 P006.2129;21192 P006.2166;21235 P006.2134;21306 P006.2152;21358 P006.2135;21421 \
    P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-66471) 67108864, degreeTerms% "04388 1;0439\
    0 -1;17085 -1;17203 -1;17358 -1;17423 -1;19229 -1;19298 -1;19765 -1;19850 -1;19230 -1;1929\
    9 -1;19766 -1;19851 -1;20896 -1;20918 -1;21045 -1;21073 -1;20241 -1;20320 -1;20508 -1;2060\
    5 -1;21191 -1;21234 -1;21305 -1;21357 -1;21192 -1;21235 -1;21306 -1;21358 -1;21421 -1;2145\
    5 -1;21483 -1;21508 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04388 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1189807) 67108864, degreeTerms% "04388 1;04389 \
    -1;17468 -1;17500 -1;17555 -1;17597 -1;20240 -1;20319 -1;20507 -1;20604 -1;20241 -2;20320 -2;2\
    0508 -2;20605 -2;21191 -2;21234 -2;21305 -2;21357 -2;21192 -1;21235 -1;21306 -1;21358 -1;2142\
    1 -1;21455 -1;21483 -1;21508 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04389 P002.0880;17468 P006.2163;17500 P006.2122;17555 P006.2171;17597 P006.2123;20240 P006.215\
    9;20319 P006.2124;20507 P006.2147;20604 P006.2125;20241 P006.2164;20320 P006.2126;20508 P006.2\
    148;20605 P006.2127;21191 P006.2160;21234 P006.2128;21305 P006.2149;21357 P006.2129;20241 P006\
    .2165;20320 P006.2130;20508 P006.2150;20605 P006.2131;21191 P006.2161;21234 P006.2132;21305 P0\
    06.2151;21357 P006.2133;21192 P006.2166;21235 P006.2134;21306 P006.2152;21358 P006.2135;21421 \
    P006.2162;21455 P006.2136;21483 P006.2153;21508 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-624277) 67108864, degreeTerms% "01786 1;01790 -\
    1;04399 -1;04478 -1;07916 -1;08162 -1;07987 -2;08202 -2;11346 -2;11686 -2;11400 -1;11737 -1;11\
    863 -1;11927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01790 P002.0769;04399 P002.0880;04478 P002.0881;07916 P002.0882;08162 P002.0883;07987 P002.088\
    4;08202 P002.0885;11346 P002.0886;11686 P002.0887;07987 P002.0888;08202 P002.0889;11346 P002.0\
    890;11686 P002.0891;11400 P002.0892;11737 P002.0893;11863 P002.0894;11927 P002.0895"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-72315) 16777216, degreeTerms% "01786 1;0178\
    9 -1;04440 -1;04478 -1;08026 -1;08162 -1;08046 -2;08202 -2;11426 -2;11686 -2;11459 -1;1173\
    7 -1;11886 -1;11927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01789 P002.0769;04440 P002.0905;04478 P002.0881;08026 P002.0898;08162 P002.0883;08046 P002.090\
    6;08202 P002.0885;11426 P002.0900;11686 P002.0887;08046 P002.0907;08202 P002.0889;11426 P002.0\
    902;11686 P002.0891;11459 P002.0908;11737 P002.0893;11886 P002.0904;11927 P002.0895"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (545597) 67108864, degreeTerms% "01786 1;0178\
    8 -1;07502 -1;07916 -1;08026 -1;08162 -1;11001 -2;11346 -2;11426 -2;11686 -2;11792 -1;1186\
    3 -1;11886 -1;11927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01788 P002.0769;07502 P002.0897;07916 P002.0882;08026 P002.0898;08162 P002.0883;11001 P002.089\
    9;11346 P002.0886;11426 P002.0900;11686 P002.0887;11001 P002.0901;11346 P002.0890;11426 P002.0\
    902;11686 P002.0891;11792 P002.0903;11863 P002.0894;11886 P002.0904;11927 P002.0895"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01786 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (154991) 33554432, degreeTerms% "01786 1;0178\
    7 -1;07534 -1;07987 -1;08046 -1;08202 -1;11001 -1;11346 -1;11426 -1;11686 -1;11052 -1;1140\
    0 -1;11459 -1;11737 -1;11792 -1;11863 -1;11886 -1;11927 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01787 P002.0909;07534 P002.0910;07987 P002.0884;08046 P002.0906;08202 P002.0885;11001 P002.089\
    9;11346 P002.0886;11426 P002.0900;11686 P002.0887;11052 P002.0911;11400 P002.0892;11459 P002.0\
    908;11737 P002.0893;11792 P002.0903;11863 P002.0894;11886 P002.0904;11927 P002.0895"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (154991) 33554432, degreeTerms% "01786 1;0178\
    7 -1;07534 -1;07987 -1;08046 -1;08202 -1;11001 -1;11346 -1;11426 -1;11686 -1;11052 -1;1140\
    0 -1;11459 -1;11737 -1;11792 -1;11863 -1;11886 -1;11927 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1595145) 33554432, degreeTerms% "04394 1;0\
    4399 -1;16079 -1;16121 -1;17205 -1;17425 -1;17218 -2;17433 -2;19308 -2;19861 -2;19317 -1;1\
    9871 -1;20920 -1;21075 -1;17507 -1;17610 -1;20331 -1;20617 -1;20344 -2;20632 -2;21238 -2;2\
    1361 -2;21244 -1;21368 -1;21456 -1;21509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04399 P002.0880;16079 P006.2106;16121 P006.2107;17205 P006.2108;17425 P006.2109;17218 P006.211\
    0;17433 P006.2111;19308 P006.2112;19861 P006.2113;17218 P006.2114;17433 P006.2115;19308 P006.2\
    116;19861 P006.2117;19317 P006.2118;19871 P006.2119;20920 P006.2120;21075 P006.2121;17507 P006\
    .2122;17610 P006.2123;20331 P006.2124;20617 P006.2125;20344 P006.2126;20632 P006.2127;21238 P0\
    06.2128;21361 P006.2129;20344 P006.2130;20632 P006.2131;21238 P006.2132;21361 P006.2133;21244 \
    P006.2172;21368 P006.2173;21456 P006.2136;21509 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2669325) 67108864, degreeTerms% "04394 1;0\
    4398 -1;16100 -1;16121 -1;17360 -1;17425 -1;17367 -2;17433 -2;19768 -2;19861 -2;19778 -1;1\
    9871 -1;21047 -1;21075 -1;17562 -1;17610 -1;20511 -1;20617 -1;20526 -2;20632 -2;21309 -2;2\
    1361 -2;21327 -1;21368 -1;21484 -1;21509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04398 P002.0880;16100 P006.2138;16121 P006.2107;17360 P006.2139;17425 P006.2109;17367 P006.214\
    0;17433 P006.2111;19768 P006.2141;19861 P006.2113;17367 P006.2142;17433 P006.2115;19768 P006.2\
    143;19861 P006.2117;19778 P006.2144;19871 P006.2119;21047 P006.2145;21075 P006.2121;17562 P006\
    .2146;17610 P006.2123;20511 P006.2147;20617 P006.2125;20526 P006.2148;20632 P006.2127;21309 P0\
    06.2149;21361 P006.2129;20526 P006.2150;20632 P006.2131;21309 P006.2151;21361 P006.2133;21327 \
    P006.2152;21368 P006.2173;21484 P006.2153;21509 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (106317) 8388608, degreeTerms% "04394 1;0439\
    7 -1;17087 -1;17205 -1;17360 -1;17425 -1;19232 -2;19308 -2;19768 -2;19861 -2;20898 -1;2092\
    0 -1;21047 -1;21075 -1;20244 -1;20331 -1;20511 -1;20617 -1;21195 -2;21238 -2;21309 -2;2136\
    1 -2;21422 -1;21456 -1;21484 -1;21509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04397 P002.0880;17087 P006.2155;17205 P006.2108;17360 P006.2139;17425 P006.2109;19232 P006.215\
    6;19308 P006.2112;19768 P006.2141;19861 P006.2113;19232 P006.2157;19308 P006.2116;19768 P006.2\
    143;19861 P006.2117;20898 P006.2158;20920 P006.2120;21047 P006.2145;21075 P006.2121;20244 P006\
    .2159;20331 P006.2124;20511 P006.2147;20617 P006.2125;21195 P006.2160;21238 P006.2128;21309 P0\
    06.2149;21361 P006.2129;21195 P006.2161;21238 P006.2132;21309 P006.2151;21361 P006.2133;21422 \
    P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-589) 2097152, degreeTerms% "04394 1;04396 \
    -1;17093 -1;17218 -1;17367 -1;17433 -1;19232 -1;19308 -1;19768 -1;19861 -1;19241 -1;19317 \
    -1;19778 -1;19871 -1;20898 -1;20920 -1;21047 -1;21075 -1;20257 -1;20344 -1;20526 -1;20632 \
    -1;21195 -1;21238 -1;21309 -1;21361 -1;21211 -1;21244 -1;21327 -1;21368 -1;21422 -1;21456 \
    -1;21484 -1;21509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04396 P006.2167;17093 P006.2168;17218 P006.2110;17367 P006.2140;17433 P006.2111;19232 P006.215\
    6;19308 P006.2112;19768 P006.2141;19861 P006.2113;19241 P006.2169;19317 P006.2118;19778 P006.2\
    144;19871 P006.2119;20898 P006.2158;20920 P006.2120;21047 P006.2145;21075 P006.2121;20257 P006\
    .2164;20344 P006.2126;20526 P006.2148;20632 P006.2127;21195 P006.2160;21238 P006.2128;21309 P0\
    06.2149;21361 P006.2129;21211 P006.2166;21244 P006.2172;21327 P006.2152;21368 P006.2173;21422 \
    P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-589) 2097152, degreeTerms% "04394 1;04396 \
    -1;17093 -1;17218 -1;17367 -1;17433 -1;19232 -1;19308 -1;19768 -1;19861 -1;19241 -1;19317 \
    -1;19778 -1;19871 -1;20898 -1;20920 -1;21047 -1;21075 -1;20257 -1;20344 -1;20526 -1;20632 \
    -1;21195 -1;21238 -1;21309 -1;21361 -1;21211 -1;21244 -1;21327 -1;21368 -1;21422 -1;21456 \
    -1;21484 -1;21509 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04394 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-22377) 33554432, degreeTerms% "04394 1;04395 -\
    1;17474 -1;17507 -1;17562 -1;17610 -1;20244 -1;20331 -1;20511 -1;20617 -1;20257 -2;20344 -2;20\
    526 -2;20632 -2;21195 -2;21238 -2;21309 -2;21361 -2;21211 -1;21244 -1;21327 -1;21368 -1;21422 \
    -1;21456 -1;21484 -1;21509 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04395 P002.0880;17474 P006.2163;17507 P006.2122;17562 P006.2146;17610 P006.2123;20244 P006.215\
    9;20331 P006.2124;20511 P006.2147;20617 P006.2125;20257 P006.2164;20344 P006.2126;20526 P006.2\
    148;20632 P006.2127;21195 P006.2160;21238 P006.2128;21309 P006.2149;21361 P006.2129;20257 P006\
    .2165;20344 P006.2130;20526 P006.2150;20632 P006.2131;21195 P006.2161;21238 P006.2132;21309 P0\
    06.2151;21361 P006.2133;21211 P006.2166;21244 P006.2172;21327 P006.2152;21368 P006.2173;21422 \
    P006.2162;21456 P006.2136;21484 P006.2153;21509 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (57103) 8388608, degreeTerms% "01802 1;01806 -1;0\
    4405 -1;04483 -1;07929 -2;08174 -2;11352 -1;11692 -1;07993 -1;08207 -1;11359 -2;11699 -2;1186\
    8 -1;11932 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01806 P002.0769;04405 P002.0880;04483 P002.0881;07929 P002.0882;08174 P002.0883;07929 P002.088\
    4;08174 P002.0885;11352 P002.0886;11692 P002.0887;07993 P002.0888;08207 P002.0889;11359 P002.0\
    890;11699 P002.0891;11359 P002.0892;11699 P002.0893;11868 P002.0894;11932 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (333217) 33554432, degreeTerms% "01802 1;0180\
    5 -1;04446 -1;04483 -1;08033 -2;08174 -2;11432 -1;11692 -1;08052 -1;08207 -1;11439 -2;1169\
    9 -2;11892 -1;11932 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01805 P002.0769;04446 P002.0905;04483 P002.0881;08033 P002.0898;08174 P002.0883;08033 P002.090\
    6;08174 P002.0885;11432 P002.0900;11692 P002.0887;08052 P002.0907;08207 P002.0889;11439 P002.0\
    902;11699 P002.0891;11439 P002.0908;11699 P002.0893;11892 P002.0904;11932 P002.0895"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (516767) 33554432, degreeTerms% "01802 1;0180\
    4 -1;07509 -1;07929 -1;08033 -1;08174 -1;11007 -1;11352 -1;11432 -1;11692 -1;11014 -1;1135\
    9 -1;11439 -1;11699 -1;11798 -1;11868 -1;11892 -1;11932 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01804 P002.0912;07509 P002.0897;07929 P002.0882;08033 P002.0898;08174 P002.0883;11007 P002.089\
    9;11352 P002.0886;11432 P002.0900;11692 P002.0887;11014 P002.0901;11359 P002.0890;11439 P002.0\
    902;11699 P002.0891;11798 P002.0903;11868 P002.0894;11892 P002.0904;11932 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (516767) 33554432, degreeTerms% "01802 1;0180\
    4 -1;07509 -1;07929 -1;08033 -1;08174 -1;11007 -1;11352 -1;11432 -1;11692 -1;11014 -1;1135\
    9 -1;11439 -1;11699 -1;11798 -1;11868 -1;11892 -1;11932 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01802 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-184949) 33554432, degreeTerms% "01802 1;01803 -\
    1;07540 -1;07993 -1;08052 -1;08207 -1;11014 -2;11359 -2;11439 -2;11699 -2;11798 -1;11868 -1;11\
    892 -1;11932 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01803 P002.0769;07540 P002.0913;07993 P002.0888;08052 P002.0907;08207 P002.0889;11014 P002.090\
    1;11359 P002.0890;11439 P002.0902;11699 P002.0891;11014 P002.0911;11359 P002.0892;11439 P002.0\
    908;11699 P002.0893;11798 P002.0903;11868 P002.0894;11892 P002.0904;11932 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1277089) 67108864, degreeTerms% "04400 1;04405 \
    -1;16080 -1;16122 -1;17207 -2;17427 -2;19309 -1;19862 -1;17219 -1;17434 -1;19310 -2;19863 -2;2\
    0921 -1;21076 -1;17508 -1;17611 -1;20333 -2;20619 -2;21239 -1;21362 -1;20345 -1;20633 -1;2124\
    0 -2;21363 -2;21457 -1;21510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04405 P002.0880;16080 P006.2106;16122 P006.2107;17207 P006.2108;17427 P006.2109;17207 P006.211\
    0;17427 P006.2111;19309 P006.2112;19862 P006.2113;17219 P006.2114;17434 P006.2115;19310 P006.2\
    116;19863 P006.2117;19310 P006.2118;19863 P006.2119;20921 P006.2120;21076 P006.2121;17508 P006\
    .2122;17611 P006.2123;20333 P006.2124;20619 P006.2125;20333 P006.2126;20619 P006.2127;21239 P0\
    06.2128;21362 P006.2129;20345 P006.2130;20633 P006.2131;21240 P006.2174;21363 P006.2175;21240 \
    P006.2172;21363 P006.2173;21457 P006.2136;21510 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-334831) 8388608, degreeTerms% "04400 1;0440\
    4 -1;16101 -1;16122 -1;17361 -2;17427 -2;19769 -1;19862 -1;17368 -1;17434 -1;19770 -2;1986\
    3 -2;21048 -1;21076 -1;17563 -1;17611 -1;20513 -2;20619 -2;21310 -1;21362 -1;20527 -1;2063\
    3 -1;21312 -2;21363 -2;21485 -1;21510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04404 P002.0880;16101 P006.2138;16122 P006.2107;17361 P006.2139;17427 P006.2109;17361 P006.214\
    0;17427 P006.2111;19769 P006.2141;19862 P006.2113;17368 P006.2142;17434 P006.2115;19770 P006.2\
    143;19863 P006.2117;19770 P006.2144;19863 P006.2119;21048 P006.2145;21076 P006.2121;17563 P006\
    .2146;17611 P006.2123;20513 P006.2147;20619 P006.2125;20513 P006.2148;20619 P006.2127;21310 P0\
    06.2149;21362 P006.2129;20527 P006.2150;20633 P006.2131;21312 P006.2151;21363 P006.2175;21312 \
    P006.2152;21363 P006.2173;21485 P006.2153;21510 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-253825) 67108864, degreeTerms% "04400 1;04403 -\
    1;17088 -1;17207 -1;17361 -1;17427 -1;19233 -1;19309 -1;19769 -1;19862 -1;19234 -1;19310 -1;19\
    770 -1;19863 -1;20899 -1;20921 -1;21048 -1;21076 -1;20246 -1;20333 -1;20513 -1;20619 -1;21196 \
    -1;21239 -1;21310 -1;21362 -1;21198 -1;21240 -1;21312 -1;21363 -1;21423 -1;21457 -1;21485 -1;2\
    1510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04403 P006.2176;17088 P006.2155;17207 P006.2108;17361 P006.2139;17427 P006.2109;19233 P006.215\
    6;19309 P006.2112;19769 P006.2141;19862 P006.2113;19234 P006.2157;19310 P006.2116;19770 P006.2\
    143;19863 P006.2117;20899 P006.2158;20921 P006.2120;21048 P006.2145;21076 P006.2121;20246 P006\
    .2159;20333 P006.2124;20513 P006.2147;20619 P006.2125;21196 P006.2160;21239 P006.2128;21310 P0\
    06.2149;21362 P006.2129;21198 P006.2161;21240 P006.2174;21312 P006.2151;21363 P006.2175;21423 \
    P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-253825) 67108864, degreeTerms% "04400 1;04403 -\
    1;17088 -1;17207 -1;17361 -1;17427 -1;19233 -1;19309 -1;19769 -1;19862 -1;19234 -1;19310 -1;19\
    770 -1;19863 -1;20899 -1;20921 -1;21048 -1;21076 -1;20246 -1;20333 -1;20513 -1;20619 -1;21196 \
    -1;21239 -1;21310 -1;21362 -1;21198 -1;21240 -1;21312 -1;21363 -1;21423 -1;21457 -1;21485 -1;2\
    1510 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (23777) 4194304, degreeTerms% "04400 1;04402 \
    -1;17094 -1;17219 -1;17368 -1;17434 -1;19234 -2;19310 -2;19770 -2;19863 -2;20899 -1;20921 \
    -1;21048 -1;21076 -1;20258 -1;20345 -1;20527 -1;20633 -1;21198 -2;21240 -2;21312 -2;21363 \
    -2;21423 -1;21457 -1;21485 -1;21510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04402 P002.0880;17094 P006.2177;17219 P006.2114;17368 P006.2142;17434 P006.2115;19234 P006.215\
    7;19310 P006.2116;19770 P006.2143;19863 P006.2117;19234 P006.2169;19310 P006.2118;19770 P006.2\
    144;19863 P006.2119;20899 P006.2158;20921 P006.2120;21048 P006.2145;21076 P006.2121;20258 P006\
    .2165;20345 P006.2130;20527 P006.2150;20633 P006.2131;21198 P006.2161;21240 P006.2174;21312 P0\
    06.2151;21363 P006.2175;21198 P006.2166;21240 P006.2172;21312 P006.2152;21363 P006.2173;21423 \
    P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At4
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04400 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (595089) 67108864, degreeTerms% "04400 1;04401 -\
    1;17475 -1;17508 -1;17563 -1;17611 -1;20246 -2;20333 -2;20513 -2;20619 -2;21196 -1;21239 -1;21\
    310 -1;21362 -1;20258 -1;20345 -1;20527 -1;20633 -1;21198 -2;21240 -2;21312 -2;21363 -2;21423 \
    -1;21457 -1;21485 -1;21510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04401 P002.0880;17475 P006.2163;17508 P006.2122;17563 P006.2146;17611 P006.2123;20246 P006.215\
    9;20333 P006.2124;20513 P006.2147;20619 P006.2125;20246 P006.2164;20333 P006.2126;20513 P006.2\
    148;20619 P006.2127;21196 P006.2160;21239 P006.2128;21310 P006.2149;21362 P006.2129;20258 P006\
    .2165;20345 P006.2130;20527 P006.2150;20633 P006.2131;21198 P006.2161;21240 P006.2174;21312 P0\
    06.2151;21363 P006.2175;21198 P006.2166;21240 P006.2172;21312 P006.2152;21363 P006.2173;21423 \
    P006.2162;21457 P006.2136;21485 P006.2153;21510 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-949269) 33554432, degreeTerms% "04406 1;04411 \
    -1;16081 -1;16123 -1;17208 -1;17428 -1;17220 -2;17435 -2;19311 -2;19864 -2;19318 -1;19872 -1;2\
    0922 -1;21077 -1;17504 -1;17606 -1;20332 -1;20618 -1;20339 -2;20626 -2;21240 -2;21363 -2;2124\
    5 -1;21369 -1;21458 -1;21511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04411 P002.0880;16081 P006.2106;16123 P006.2107;17208 P006.2108;17428 P006.2109;17220 P006.211\
    0;17435 P006.2111;19311 P006.2112;19864 P006.2113;17220 P006.2114;17435 P006.2115;19311 P006.2\
    116;19864 P006.2117;19318 P006.2118;19872 P006.2119;20922 P006.2120;21077 P006.2121;17504 P006\
    .2122;17606 P006.2123;20332 P006.2124;20618 P006.2125;20339 P006.2126;20626 P006.2127;21240 P0\
    06.2128;21363 P006.2129;20339 P006.2130;20626 P006.2131;21240 P006.2132;21363 P006.2133;21245 \
    P006.2134;21369 P006.2135;21458 P006.2136;21511 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3375861) 67108864, degreeTerms% "04406 1;0\
    4410 -1;16102 -1;16123 -1;17362 -1;17428 -1;17369 -2;17435 -2;19771 -2;19864 -2;19779 -1;1\
    9872 -1;21049 -1;21077 -1;17558 -1;17606 -1;20512 -1;20618 -1;20520 -2;20626 -2;21311 -2;2\
    1363 -2;21321 -1;21369 -1;21486 -1;21511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04410 P002.0880;16102 P006.2138;16123 P006.2107;17362 P006.2139;17428 P006.2109;17369 P006.214\
    0;17435 P006.2111;19771 P006.2141;19864 P006.2113;17369 P006.2142;17435 P006.2115;19771 P006.2\
    143;19864 P006.2117;19779 P006.2144;19872 P006.2119;21049 P006.2145;21077 P006.2121;17558 P006\
    .2146;17606 P006.2123;20512 P006.2147;20618 P006.2125;20520 P006.2148;20626 P006.2127;21311 P0\
    06.2149;21363 P006.2129;20520 P006.2150;20626 P006.2131;21311 P006.2151;21363 P006.2133;21321 \
    P006.2152;21369 P006.2135;21486 P006.2153;21511 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-62341) 33554432, degreeTerms% "04406 1;04409 -\
    1;17089 -1;17208 -1;17362 -1;17428 -1;19235 -2;19311 -2;19771 -2;19864 -2;20900 -1;20922 -1;21\
    049 -1;21077 -1;20245 -1;20332 -1;20512 -1;20618 -1;21197 -2;21240 -2;21311 -2;21363 -2;21424 \
    -1;21458 -1;21486 -1;21511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04409 P002.0880;17089 P006.2155;17208 P006.2108;17362 P006.2139;17428 P006.2109;19235 P006.215\
    6;19311 P006.2112;19771 P006.2141;19864 P006.2113;19235 P006.2157;19311 P006.2116;19771 P006.2\
    143;19864 P006.2117;20900 P006.2158;20922 P006.2120;21049 P006.2145;21077 P006.2121;20245 P006\
    .2159;20332 P006.2124;20512 P006.2147;20618 P006.2125;21197 P006.2160;21240 P006.2128;21311 P0\
    06.2149;21363 P006.2129;21197 P006.2161;21240 P006.2132;21311 P006.2151;21363 P006.2133;21424 \
    P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-409523) 33554432, degreeTerms% "04406 1;04\
    408 -1;17095 -1;17220 -1;17369 -1;17435 -1;19235 -1;19311 -1;19771 -1;19864 -1;19242 -1;19\
    318 -1;19779 -1;19872 -1;20900 -1;20922 -1;21049 -1;21077 -1;20252 -1;20339 -1;20520 -1;20\
    626 -1;21197 -1;21240 -1;21311 -1;21363 -1;21206 -1;21245 -1;21321 -1;21369 -1;21424 -1;21\
    458 -1;21486 -1;21511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04408 P006.2167;17095 P006.2168;17220 P006.2110;17369 P006.2140;17435 P006.2111;19235 P006.215\
    6;19311 P006.2112;19771 P006.2141;19864 P006.2113;19242 P006.2169;19318 P006.2118;19779 P006.2\
    144;19872 P006.2119;20900 P006.2158;20922 P006.2120;21049 P006.2145;21077 P006.2121;20252 P006\
    .2164;20339 P006.2126;20520 P006.2148;20626 P006.2127;21197 P006.2160;21240 P006.2128;21311 P0\
    06.2149;21363 P006.2129;21206 P006.2166;21245 P006.2134;21321 P006.2152;21369 P006.2135;21424 \
    P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-409523) 33554432, degreeTerms% "04406 1;04\
    408 -1;17095 -1;17220 -1;17369 -1;17435 -1;19235 -1;19311 -1;19771 -1;19864 -1;19242 -1;19\
    318 -1;19779 -1;19872 -1;20900 -1;20922 -1;21049 -1;21077 -1;20252 -1;20339 -1;20520 -1;20\
    626 -1;21197 -1;21240 -1;21311 -1;21363 -1;21206 -1;21245 -1;21321 -1;21369 -1;21424 -1;21\
    458 -1;21486 -1;21511 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03184
end
end

/- ENReplay.Batches.Degree.B0050 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04406 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-163723) 33554432, degreeTerms% "04406 1;04407 -\
    1;17471 -1;17504 -1;17558 -1;17606 -1;20245 -1;20332 -1;20512 -1;20618 -1;20252 -2;20339 -2;20\
    520 -2;20626 -2;21197 -2;21240 -2;21311 -2;21363 -2;21206 -1;21245 -1;21321 -1;21369 -1;21424 \
    -1;21458 -1;21486 -1;21511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04407 P002.0880;17471 P006.2163;17504 P006.2122;17558 P006.2146;17606 P006.2123;20245 P006.215\
    9;20332 P006.2124;20512 P006.2147;20618 P006.2125;20252 P006.2164;20339 P006.2126;20520 P006.2\
    148;20626 P006.2127;21197 P006.2160;21240 P006.2128;21311 P006.2149;21363 P006.2129;20252 P006\
    .2165;20339 P006.2130;20520 P006.2150;20626 P006.2131;21197 P006.2161;21240 P006.2132;21311 P0\
    06.2151;21363 P006.2133;21206 P006.2166;21245 P006.2134;21321 P006.2152;21369 P006.2135;21424 \
    P006.2162;21458 P006.2136;21486 P006.2153;21511 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-868909) 67108864, degreeTerms% "01814 1;01817 -\
    1;04417 -1;04487 -1;07935 -1;08179 -1;08007 -2;08212 -2;11366 -2;11705 -2;11413 -1;11742 -1;11\
    874 -1;11937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01817 P002.0769;04417 P002.0905;04487 P002.0881;07935 P002.0898;08179 P002.0883;08007 P002.090\
    6;08212 P002.0885;11366 P002.0900;11705 P002.0887;08007 P002.0907;08212 P002.0889;11366 P002.0\
    902;11705 P002.0891;11413 P002.0908;11742 P002.0893;11874 P002.0904;11937 P002.0895"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-659355) 16777216, degreeTerms% "01814 1;01818 -\
    1;04416 -1;04487 -1;07934 -1;08179 -1;08006 -2;08212 -2;11365 -2;11705 -2;11412 -1;11742 -1;11\
    873 -1;11937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01818 P002.0769;04416 P002.0880;04487 P002.0881;07934 P002.0882;08179 P002.0883;08006 P002.088\
    4;08212 P002.0885;11365 P002.0886;11705 P002.0887;08006 P002.0888;08212 P002.0889;11365 P002.0\
    890;11705 P002.0891;11412 P002.0892;11742 P002.0893;11873 P002.0894;11937 P002.0895"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111349) 8388608, degreeTerms% "01814 1;0181\
    6 -1;07514 -1;07935 -1;07934 -1;08179 -1;11020 -2;11366 -2;11365 -2;11705 -2;11803 -1;1187\
    4 -1;11873 -1;11937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01816 P002.0769;07514 P002.0897;07934 P002.0882;07935 P002.0898;08179 P002.0883;11020 P002.089\
    9;11365 P002.0886;11366 P002.0900;11705 P002.0887;11020 P002.0901;11365 P002.0890;11366 P002.0\
    902;11705 P002.0891;11803 P002.0903;11873 P002.0894;11874 P002.0904;11937 P002.0895"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01814 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-135363) 8388608, degreeTerms% "01814 1;0181\
    5 -1;07546 -1;08007 -1;08006 -1;08212 -1;11020 -1;11366 -1;11365 -1;11705 -1;11057 -1;1141\
    3 -1;11412 -1;11742 -1;11803 -1;11874 -1;11873 -1;11937 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01815 P002.0909;07546 P002.0910;08006 P002.0884;08007 P002.0906;08212 P002.0885;11020 P002.089\
    9;11365 P002.0886;11366 P002.0900;11705 P002.0887;11057 P002.0911;11412 P002.0892;11413 P002.0\
    908;11742 P002.0893;11803 P002.0903;11873 P002.0894;11874 P002.0904;11937 P002.0895"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-135363) 8388608, degreeTerms% "01814 1;0181\
    5 -1;07546 -1;08007 -1;08006 -1;08212 -1;11020 -1;11366 -1;11365 -1;11705 -1;11057 -1;1141\
    3 -1;11412 -1;11742 -1;11803 -1;11874 -1;11873 -1;11937 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (455089) 67108864, degreeTerms% "04412 1;0441\
    7 -1;16082 -1;16124 -1;17209 -1;17429 -1;17222 -2;17437 -2;19312 -2;19866 -2;19320 -1;1987\
    5 -1;20923 -1;21079 -1;17509 -1;17613 -1;20334 -1;20621 -1;20347 -2;20636 -2;21241 -2;2136\
    5 -2;21249 -1;21374 -1;21462 -1;21515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04417 P002.0880;16082 P006.2106;16124 P006.2107;17209 P006.2108;17429 P006.2109;17222 P006.211\
    0;17437 P006.2111;19312 P006.2112;19866 P006.2113;17222 P006.2114;17437 P006.2115;19312 P006.2\
    116;19866 P006.2117;19320 P006.2118;19875 P006.2119;20923 P006.2120;21079 P006.2121;17509 P006\
    .2122;17613 P006.2123;20334 P006.2124;20621 P006.2125;20347 P006.2126;20636 P006.2127;21241 P0\
    06.2128;21365 P006.2129;20347 P006.2130;20636 P006.2131;21241 P006.2132;21365 P006.2133;21249 \
    P006.2172;21374 P006.2173;21462 P006.2136;21515 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1112327) 67108864, degreeTerms% "04412 1;04416 \
    -1;16103 -1;16124 -1;17363 -1;17429 -1;17372 -2;17437 -2;19773 -2;19866 -2;19782 -1;19875 -1;2\
    1051 -1;21079 -1;17564 -1;17613 -1;20515 -1;20621 -1;20530 -2;20636 -2;21314 -2;21365 -2;2133\
    0 -1;21374 -1;21490 -1;21515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04416 P002.0880;16103 P006.2138;16124 P006.2107;17363 P006.2139;17429 P006.2109;17372 P006.214\
    0;17437 P006.2111;19773 P006.2141;19866 P006.2113;17372 P006.2142;17437 P006.2115;19773 P006.2\
    143;19866 P006.2117;19782 P006.2144;19875 P006.2119;21051 P006.2145;21079 P006.2121;17564 P006\
    .2146;17613 P006.2123;20515 P006.2147;20621 P006.2125;20530 P006.2148;20636 P006.2127;21314 P0\
    06.2149;21365 P006.2129;20530 P006.2150;20636 P006.2131;21314 P006.2151;21365 P006.2133;21330 \
    P006.2152;21374 P006.2173;21490 P006.2153;21515 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-927251) 67108864, degreeTerms% "04412 1;04415 -\
    1;17090 -1;17209 -1;17363 -1;17429 -1;19236 -2;19312 -2;19773 -2;19866 -2;20901 -1;20923 -1;21\
    051 -1;21079 -1;20247 -1;20334 -1;20515 -1;20621 -1;21199 -2;21241 -2;21314 -2;21365 -2;21428 \
    -1;21462 -1;21490 -1;21515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04415 P002.0880;17090 P006.2155;17209 P006.2108;17363 P006.2139;17429 P006.2109;19236 P006.215\
    6;19312 P006.2112;19773 P006.2141;19866 P006.2113;19236 P006.2157;19312 P006.2116;19773 P006.2\
    143;19866 P006.2117;20901 P006.2158;20923 P006.2120;21051 P006.2145;21079 P006.2121;20247 P006\
    .2159;20334 P006.2124;20515 P006.2147;20621 P006.2125;21199 P006.2160;21241 P006.2128;21314 P0\
    06.2149;21365 P006.2129;21199 P006.2161;21241 P006.2132;21314 P006.2151;21365 P006.2133;21428 \
    P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-270115) 16777216, degreeTerms% "04412 1;04414 -\
    1;17097 -1;17222 -1;17372 -1;17437 -1;19236 -1;19312 -1;19773 -1;19866 -1;19244 -1;19320 -1;19\
    782 -1;19875 -1;20901 -1;20923 -1;21051 -1;21079 -1;20260 -1;20347 -1;20530 -1;20636 -1;21199 \
    -1;21241 -1;21314 -1;21365 -1;21213 -1;21249 -1;21330 -1;21374 -1;21428 -1;21462 -1;21490 -1;2\
    1515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04414 P006.2167;17097 P006.2168;17222 P006.2110;17372 P006.2140;17437 P006.2111;19236 P006.215\
    6;19312 P006.2112;19773 P006.2141;19866 P006.2113;19244 P006.2169;19320 P006.2118;19782 P006.2\
    144;19875 P006.2119;20901 P006.2158;20923 P006.2120;21051 P006.2145;21079 P006.2121;20260 P006\
    .2164;20347 P006.2126;20530 P006.2148;20636 P006.2127;21199 P006.2160;21241 P006.2128;21314 P0\
    06.2149;21365 P006.2129;21213 P006.2166;21249 P006.2172;21330 P006.2152;21374 P006.2173;21428 \
    P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-270115) 16777216, degreeTerms% "04412 1;04\
    414 -1;17097 -1;17222 -1;17372 -1;17437 -1;19236 -1;19312 -1;19773 -1;19866 -1;19244 -1;19\
    320 -1;19782 -1;19875 -1;20901 -1;20923 -1;21051 -1;21079 -1;20260 -1;20347 -1;20530 -1;20\
    636 -1;21199 -1;21241 -1;21314 -1;21365 -1;21213 -1;21249 -1;21330 -1;21374 -1;21428 -1;21\
    462 -1;21490 -1;21515 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04412 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (846433) 33554432, degreeTerms% "04412 1;04413 -\
    1;17476 -1;17509 -1;17564 -1;17613 -1;20247 -1;20334 -1;20515 -1;20621 -1;20260 -2;20347 -2;20\
    530 -2;20636 -2;21199 -2;21241 -2;21314 -2;21365 -2;21213 -1;21249 -1;21330 -1;21374 -1;21428 \
    -1;21462 -1;21490 -1;21515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04413 P002.0880;17476 P006.2163;17509 P006.2122;17564 P006.2146;17613 P006.2123;20247 P006.215\
    9;20334 P006.2124;20515 P006.2147;20621 P006.2125;20260 P006.2164;20347 P006.2126;20530 P006.2\
    148;20636 P006.2127;21199 P006.2160;21241 P006.2128;21314 P006.2149;21365 P006.2129;20260 P006\
    .2165;20347 P006.2130;20530 P006.2150;20636 P006.2131;21199 P006.2161;21241 P006.2132;21314 P0\
    06.2151;21365 P006.2133;21213 P006.2166;21249 P006.2172;21330 P006.2152;21374 P006.2173;21428 \
    P006.2162;21462 P006.2136;21490 P006.2153;21515 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1940821) 67108864, degreeTerms% "01826 1;0\
    1830 -1;04424 -1;04491 -1;07942 -1;08190 -1;08000 -1;08189 -1;11373 -1;11710 -1;08014 -1;0\
    8216 -1;11380 -1;11717 -1;11407 -1;11716 -1;11881 -1;11942 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01830 P002.0769;04424 R000.0003;04491 P002.0881;08000 P002.0898;08189 P002.0883;07942 P002.090\
    6;08190 P002.0915;11373 P002.0917;11710 P002.0887;08014 P002.0919;08216 P002.0889;11407 P002.0\
    902;11716 P002.0891;11380 P002.0908;11717 P002.0916;11881 P002.0918;11942 P002.0895"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (41041) 33554432, degreeTerms% "01826 1;0183\
    1 -1;04423 -1;04491 -1;07999 -1;08190 -1;07941 -1;08189 -1;11372 -1;11710 -1;08013 -1;0821\
    6 -1;11406 -1;11717 -1;11379 -1;11716 -1;11880 -1;11942 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01831 P002.0769;04423 P002.0880;04491 P002.0881;07941 P002.0882;08189 P002.0883;07999 P002.088\
    4;08190 P002.0915;11372 P002.0886;11710 P002.0887;08013 P002.0888;08216 P002.0889;11379 P002.0\
    890;11716 P002.0891;11406 P002.0892;11717 P002.0916;11880 P002.0894;11942 P002.0895"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-560795) 8388608, degreeTerms% "01826 1;01828 -\
    1;07521 -1;07942 -1;07999 -1;08190 -1;11025 -1;11373 -1;11372 -1;11710 -1;11032 -1;11380 -1;11\
    406 -1;11717 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01828 P002.0769;07521 R000.0004;07999 P002.0884;07942 P002.0906;08190 P002.0915;11025 P002.089\
    9;11372 P002.0886;11373 P002.0917;11710 P002.0887;11032 P002.0920;11406 P002.0892;11380 P002.0\
    908;11717 P002.0916;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (226833) 67108864, degreeTerms% "01826 1;01829 -\
    1;07520 -1;08000 -1;07941 -1;08189 -1;11025 -1;11373 -1;11372 -1;11710 -1;11031 -1;11407 -1;11\
    379 -1;11716 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01829 P002.0769;07520 P002.0897;07941 P002.0882;08000 P002.0898;08189 P002.0883;11025 P002.089\
    9;11372 P002.0886;11373 P002.0917;11710 P002.0887;11031 P002.0901;11379 P002.0890;11407 P002.0\
    902;11716 P002.0891;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01826 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1618531) 67108864, degreeTerms% "01826 1;01827 \
    -1;07551 -1;08014 -1;08013 -1;08216 -1;11032 -1;11380 -1;11406 -1;11717 -1;11031 -1;11407 -1;1\
    1379 -1;11716 -1;11808 -1;11881 -1;11880 -1;11942 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01827 P002.0769;07551 P002.0913;08013 P002.0888;08014 P002.0919;08216 P002.0889;11031 P002.090\
    1;11379 P002.0890;11407 P002.0902;11716 P002.0891;11032 P002.0920;11406 P002.0892;11380 P002.0\
    908;11717 P002.0916;11808 P002.0903;11880 P002.0894;11881 P002.0918;11942 P002.0895"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1148167) 67108864, degreeTerms% "04418 1;04424 -\
    1;16083 -1;16125 -1;17210 -1;17431 -1;17221 -1;17436 -1;19313 -1;19867 -1;17223 -1;17438 -1;19\
    314 -1;19868 -1;19319 -1;19874 -1;20924 -1;21080 -1;17510 -1;17614 -1;20335 -1;20622 -1;20346 \
    -1;20635 -1;21242 -1;21366 -1;20348 -1;20637 -1;21243 -1;21367 -1;21248 -1;21373 -1;21463 -1;2\
    1516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04424 P002.0880;16083 P006.2106;16125 P006.2107;17210 P006.2108;17431 P006.2109;17221 P006.211\
    0;17436 P006.2111;19313 P006.2112;19867 P006.2113;17223 P006.2114;17438 P006.2115;19314 P006.2\
    116;19868 P006.2117;19319 P006.2118;19874 P006.2119;20924 P006.2120;21080 P006.2121;17510 P006\
    .2122;17614 P006.2123;20335 P006.2124;20622 P006.2125;20346 P006.2126;20635 P006.2127;21242 P0\
    06.2128;21366 P006.2129;20348 P006.2130;20637 P006.2131;21243 P006.2132;21367 P006.2133;21248 \
    P006.2172;21373 P006.2173;21463 P006.2136;21516 P006.2137"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1341633) 67108864, degreeTerms% "04418 1;04\
    423 -1;16104 -1;16125 -1;17365 -1;17431 -1;17370 -1;17436 -1;19774 -1;19867 -1;17373 -1;17\
    438 -1;19775 -1;19868 -1;19781 -1;19874 -1;21052 -1;21080 -1;17565 -1;17614 -1;20516 -1;20\
    622 -1;20529 -1;20635 -1;21315 -1;21366 -1;20531 -1;20637 -1;21316 -1;21367 -1;21329 -1;21\
    373 -1;21491 -1;21516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04423 P002.0880;16104 P006.2138;16125 P006.2107;17365 P006.2139;17431 P006.2109;17370 P006.214\
    0;17436 P006.2111;19774 P006.2141;19867 P006.2113;17373 P006.2142;17438 P006.2115;19775 P006.2\
    143;19868 P006.2117;19781 P006.2144;19874 P006.2119;21052 P006.2145;21080 P006.2121;17565 P006\
    .2146;17614 P006.2123;20516 P006.2147;20622 P006.2125;20529 P006.2148;20635 P006.2127;21315 P0\
    06.2149;21366 P006.2129;20531 P006.2150;20637 P006.2131;21316 P006.2151;21367 P006.2133;21329 \
    P006.2152;21373 P006.2173;21491 P006.2153;21516 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5270931) 67108864, degreeTerms% "04418 1;04\
    422 -1;17091 -1;17210 -1;17365 -1;17431 -1;19237 -1;19313 -1;19774 -1;19867 -1;19238 -1;19\
    314 -1;19775 -1;19868 -1;20902 -1;20924 -1;21052 -1;21080 -1;20248 -1;20335 -1;20516 -1;20\
    622 -1;21200 -1;21242 -1;21315 -1;21366 -1;21201 -1;21243 -1;21316 -1;21367 -1;21429 -1;21\
    463 -1;21491 -1;21516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04422 P002.0880;17091 P006.2155;17210 P006.2108;17365 P006.2139;17431 P006.2109;19237 P006.215\
    6;19313 P006.2112;19774 P006.2141;19867 P006.2113;19238 P006.2157;19314 P006.2116;19775 P006.2\
    143;19868 P006.2117;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20248 P006\
    .2159;20335 P006.2124;20516 P006.2147;20622 P006.2125;21200 P006.2160;21242 P006.2128;21315 P0\
    06.2149;21366 P006.2129;21201 P006.2161;21243 P006.2132;21316 P006.2151;21367 P006.2133;21429 \
    P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (22689) 2097152, degreeTerms% "04418 1;04421 \
    -1;17096 -1;17221 -1;17370 -1;17436 -1;19237 -1;19313 -1;19774 -1;19867 -1;19243 -1;19319 \
    -1;19781 -1;19874 -1;20902 -1;20924 -1;21052 -1;21080 -1;20259 -1;20346 -1;20529 -1;20635 \
    -1;21200 -1;21242 -1;21315 -1;21366 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;21463 \
    -1;21491 -1;21516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04421 P002.0880;17096 P006.2168;17221 P006.2110;17370 P006.2140;17436 P006.2111;19237 P006.215\
    6;19313 P006.2112;19774 P006.2141;19867 P006.2113;19243 P006.2169;19319 P006.2118;19781 P006.2\
    144;19874 P006.2119;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20259 P006\
    .2164;20346 P006.2126;20529 P006.2148;20635 P006.2127;21200 P006.2160;21242 P006.2128;21315 P0\
    06.2149;21366 P006.2129;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 \
    P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3480191) 67108864, degreeTerms% "04418 1;04\
    420 -1;17098 -1;17223 -1;17373 -1;17438 -1;19238 -1;19314 -1;19775 -1;19868 -1;19243 -1;19\
    319 -1;19781 -1;19874 -1;20902 -1;20924 -1;21052 -1;21080 -1;20261 -1;20348 -1;20531 -1;20\
    637 -1;21201 -1;21243 -1;21316 -1;21367 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;21\
    463 -1;21491 -1;21516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04420 P002.0880;17098 P006.2177;17223 P006.2114;17373 P006.2142;17438 P006.2115;19238 P006.215\
    7;19314 P006.2116;19775 P006.2143;19868 P006.2117;19243 P006.2169;19319 P006.2118;19781 P006.2\
    144;19874 P006.2119;20902 P006.2158;20924 P006.2120;21052 P006.2145;21080 P006.2121;20261 P006\
    .2165;20348 P006.2130;20531 P006.2150;20637 P006.2131;21201 P006.2161;21243 P006.2132;21316 P0\
    06.2151;21367 P006.2133;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 \
    P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At4
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04418 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (210097) 33554432, degreeTerms% "04418 1;0441\
    9 -1;17477 -1;17510 -1;17565 -1;17614 -1;20248 -1;20335 -1;20516 -1;20622 -1;20259 -1;2034\
    6 -1;20529 -1;20635 -1;21200 -1;21242 -1;21315 -1;21366 -1;20261 -1;20348 -1;20531 -1;2063\
    7 -1;21201 -1;21243 -1;21316 -1;21367 -1;21212 -1;21248 -1;21329 -1;21373 -1;21429 -1;2146\
    3 -1;21491 -1;21516 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04419 P002.0880;17477 P006.2163;17510 P006.2122;17565 P006.2146;17614 P006.2123;20248 P006.215\
    9;20335 P006.2124;20516 P006.2147;20622 P006.2125;20259 P006.2164;20346 P006.2126;20529 P006.2\
    148;20635 P006.2127;21200 P006.2160;21242 P006.2128;21315 P006.2149;21366 P006.2129;20261 P006\
    .2165;20348 P006.2130;20531 P006.2150;20637 P006.2131;21201 P006.2161;21243 P006.2132;21316 P0\
    06.2151;21367 P006.2133;21212 P006.2166;21248 P006.2172;21329 P006.2152;21373 P006.2173;21429 \
    P006.2162;21463 P006.2136;21491 P006.2153;21516 P006.2137"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1856267) 67108864, degreeTerms% "04425 1;04429 -\
    1;16084 -1;16126 -1;17225 -3;17440 -3;19322 -3;19877 -3;20925 -1;21081 -1;17502 -1;17605 -1;20\
    338 -3;20625 -3;21244 -3;21368 -3;21464 -1;21517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04429 P002.0880;16084 P006.2106;16126 P006.2107;17225 P006.2108;17440 P006.2109;17225 P006.211\
    0;17440 P006.2111;19322 P006.2112;19877 P006.2113;17225 P006.2114;17440 P006.2115;19322 P006.2\
    116;19877 P006.2117;19322 P006.2118;19877 P006.2119;20925 P006.2120;21081 P006.2121;17502 P006\
    .2122;17605 P006.2123;20338 P006.2124;20625 P006.2125;20338 P006.2126;20625 P006.2127;21244 P0\
    06.2128;21368 P006.2129;20338 P006.2130;20625 P006.2131;21244 P006.2132;21368 P006.2133;21244 \
    P006.2134;21368 P006.2135;21464 P006.2136;21517 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-965853) 67108864, degreeTerms% "04425 1;04428 -\
    1;16106 -1;16126 -1;17375 -3;17440 -3;19784 -3;19877 -3;21055 -1;21081 -1;17557 -1;17605 -1;20\
    519 -3;20625 -3;21320 -3;21368 -3;21492 -1;21517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04428 P002.0880;16106 P006.2138;16126 P006.2107;17375 P006.2139;17440 P006.2109;17375 P006.214\
    0;17440 P006.2111;19784 P006.2141;19877 P006.2113;17375 P006.2142;17440 P006.2115;19784 P006.2\
    143;19877 P006.2117;19784 P006.2144;19877 P006.2119;21055 P006.2145;21081 P006.2121;17557 P006\
    .2146;17605 P006.2123;20519 P006.2147;20625 P006.2125;20519 P006.2148;20625 P006.2127;21320 P0\
    06.2149;21368 P006.2129;20519 P006.2150;20625 P006.2131;21320 P006.2151;21368 P006.2133;21320 \
    P006.2152;21368 P006.2135;21492 P006.2153;21517 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 -\
    1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;21\
    055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;21430 \
    -1;21464 -1;21492 -1;21517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04427 P006.2154;17100 P006.2155;17225 P006.2108;17375 P006.2139;17440 P006.2109;19246 P006.215\
    6;19322 P006.2112;19784 P006.2141;19877 P006.2113;19246 P006.2157;19322 P006.2116;19784 P006.2\
    143;19877 P006.2117;20905 P006.2158;20925 P006.2120;21055 P006.2145;21081 P006.2121;20251 P006\
    .2159;20338 P006.2124;20519 P006.2147;20625 P006.2125;21205 P006.2160;21244 P006.2128;21320 P0\
    06.2149;21368 P006.2129;21205 P006.2161;21244 P006.2132;21320 P006.2151;21368 P006.2133;21430 \
    P006.2162;21464 P006.2136;21492 P006.2153;21517 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 \
    -1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;2\
    1055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;2143\
    0 -1;21464 -1;21492 -1;21517 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-274345) 16777216, degreeTerms% "04425 1;04427 \
    -1;17100 -1;17225 -1;17375 -1;17440 -1;19246 -2;19322 -2;19784 -2;19877 -2;20905 -1;20925 -1;2\
    1055 -1;21081 -1;20251 -1;20338 -1;20519 -1;20625 -1;21205 -2;21244 -2;21320 -2;21368 -2;2143\
    0 -1;21464 -1;21492 -1;21517 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04425 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (422225) 67108864, degreeTerms% "04425 1;04426 -\
    1;17470 -1;17502 -1;17557 -1;17605 -1;20251 -3;20338 -3;20519 -3;20625 -3;21205 -3;21244 -3;21\
    320 -3;21368 -3;21430 -1;21464 -1;21492 -1;21517 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04426 P002.0880;17470 P006.2163;17502 P006.2122;17557 P006.2146;17605 P006.2123;20251 P006.215\
    9;20338 P006.2124;20519 P006.2147;20625 P006.2125;20251 P006.2164;20338 P006.2126;20519 P006.2\
    148;20625 P006.2127;21205 P006.2160;21244 P006.2128;21320 P006.2149;21368 P006.2129;20251 P006\
    .2165;20338 P006.2130;20519 P006.2150;20625 P006.2131;21205 P006.2161;21244 P006.2132;21320 P0\
    06.2151;21368 P006.2133;21205 P006.2166;21244 P006.2134;21320 P006.2152;21368 P006.2135;21430 \
    P006.2162;21464 P006.2136;21492 P006.2153;21517 P006.2137"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1568327) 67108864, degreeTerms% "04430 1;04435 \
    -1;16086 -1;16127 -1;17226 -1;17441 -1;17227 -2;17442 -2;19323 -2;19879 -2;19324 -1;19880 -1;2\
    0926 -1;21083 -1;17505 -1;17608 -1;20340 -1;20628 -1;20341 -2;20629 -2;21246 -2;21371 -2;2124\
    7 -1;21372 -1;21467 -1;21519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04435 P002.0880;16086 P006.2106;16127 P006.2107;17226 P006.2108;17441 P006.2109;17227 P006.211\
    0;17442 P006.2111;19323 P006.2112;19879 P006.2113;17227 P006.2114;17442 P006.2115;19323 P006.2\
    116;19879 P006.2117;19324 P006.2118;19880 P006.2119;20926 P006.2120;21083 P006.2121;17505 P006\
    .2122;17608 P006.2123;20340 P006.2124;20628 P006.2125;20341 P006.2126;20629 P006.2127;21246 P0\
    06.2128;21371 P006.2129;20341 P006.2130;20629 P006.2131;21246 P006.2132;21371 P006.2133;21247 \
    P006.2134;21372 P006.2135;21467 P006.2136;21519 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (75725) 16777216, degreeTerms% "04430 1;0443\
    4 -1;16105 -1;16127 -1;17376 -1;17441 -1;17378 -2;17442 -2;19786 -2;19879 -2;19787 -1;1988\
    0 -1;21057 -1;21083 -1;17560 -1;17608 -1;20522 -1;20628 -1;20523 -2;20629 -2;21323 -2;2137\
    1 -2;21324 -1;21372 -1;21494 -1;21519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04434 P002.0880;16105 P006.2170;16127 P006.2107;17376 P006.2139;17441 P006.2109;17378 P006.214\
    0;17442 P006.2111;19786 P006.2141;19879 P006.2113;17378 P006.2142;17442 P006.2115;19786 P006.2\
    143;19879 P006.2117;19787 P006.2144;19880 P006.2119;21057 P006.2145;21083 P006.2121;17560 P006\
    .2146;17608 P006.2123;20522 P006.2147;20628 P006.2125;20523 P006.2148;20629 P006.2127;21323 P0\
    06.2149;21371 P006.2129;20523 P006.2150;20629 P006.2131;21323 P006.2151;21371 P006.2133;21324 \
    P006.2152;21372 P006.2135;21494 P006.2153;21519 P006.2137"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1270973) 33554432, degreeTerms% "04430 1;0\
    4433 -1;17101 -1;17226 -1;17376 -1;17441 -1;19247 -2;19323 -2;19786 -2;19879 -2;20906 -1;2\
    0926 -1;21057 -1;21083 -1;20253 -1;20340 -1;20522 -1;20628 -1;21207 -2;21246 -2;21323 -2;2\
    1371 -2;21433 -1;21467 -1;21494 -1;21519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04433 P002.0880;17101 P006.2155;17226 P006.2108;17376 P006.2139;17441 P006.2109;19247 P006.215\
    6;19323 P006.2112;19786 P006.2141;19879 P006.2113;19247 P006.2157;19323 P006.2116;19786 P006.2\
    143;19879 P006.2117;20906 P006.2158;20926 P006.2120;21057 P006.2145;21083 P006.2121;20253 P006\
    .2159;20340 P006.2124;20522 P006.2147;20628 P006.2125;21207 P006.2160;21246 P006.2128;21323 P0\
    06.2149;21371 P006.2129;21207 P006.2161;21246 P006.2132;21323 P006.2151;21371 P006.2133;21433 \
    P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-9306135) 67108864, degreeTerms% "04430 1;04\
    432 -1;17102 -1;17227 -1;17378 -1;17442 -1;19247 -1;19323 -1;19786 -1;19879 -1;19248 -1;19\
    324 -1;19787 -1;19880 -1;20906 -1;20926 -1;21057 -1;21083 -1;20254 -1;20341 -1;20523 -1;20\
    629 -1;21207 -1;21246 -1;21323 -1;21371 -1;21208 -1;21247 -1;21324 -1;21372 -1;21433 -1;21\
    467 -1;21494 -1;21519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04432 P006.2167;17102 P006.2168;17227 P006.2110;17378 P006.2140;17442 P006.2111;19247 P006.215\
    6;19323 P006.2112;19786 P006.2141;19879 P006.2113;19248 P006.2169;19324 P006.2118;19787 P006.2\
    144;19880 P006.2119;20906 P006.2158;20926 P006.2120;21057 P006.2145;21083 P006.2121;20254 P006\
    .2164;20341 P006.2126;20523 P006.2148;20629 P006.2127;21207 P006.2160;21246 P006.2128;21323 P0\
    06.2149;21371 P006.2129;21208 P006.2166;21247 P006.2134;21324 P006.2152;21372 P006.2135;21433 \
    P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-9306135) 67108864, degreeTerms% "04430 1;04\
    432 -1;17102 -1;17227 -1;17378 -1;17442 -1;19247 -1;19323 -1;19786 -1;19879 -1;19248 -1;19\
    324 -1;19787 -1;19880 -1;20906 -1;20926 -1;21057 -1;21083 -1;20254 -1;20341 -1;20523 -1;20\
    629 -1;21207 -1;21246 -1;21323 -1;21371 -1;21208 -1;21247 -1;21324 -1;21372 -1;21433 -1;21\
    467 -1;21494 -1;21519 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04430 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-472755) 16777216, degreeTerms% "04430 1;04431 -\
    1;17472 -1;17505 -1;17560 -1;17608 -1;20253 -1;20340 -1;20522 -1;20628 -1;20254 -2;20341 -2;20\
    523 -2;20629 -2;21207 -2;21246 -2;21323 -2;21371 -2;21208 -1;21247 -1;21324 -1;21372 -1;21433 \
    -1;21467 -1;21494 -1;21519 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04431 P002.0880;17472 P006.2163;17505 P006.2122;17560 P006.2146;17608 P006.2123;20253 P006.215\
    9;20340 P006.2124;20522 P006.2147;20628 P006.2125;20254 P006.2164;20341 P006.2126;20523 P006.2\
    148;20629 P006.2127;21207 P006.2160;21246 P006.2128;21323 P006.2149;21371 P006.2129;20254 P006\
    .2165;20341 P006.2130;20523 P006.2150;20629 P006.2131;21207 P006.2161;21246 P006.2132;21323 P0\
    06.2151;21371 P006.2133;21208 P006.2166;21247 P006.2134;21324 P006.2152;21372 P006.2135;21433 \
    P006.2162;21467 P006.2136;21494 P006.2153;21519 P006.2137"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-895705) 33554432, degreeTerms% "01782 1;01785 -\
    1;04441 -1;04477 -1;08027 -1;08161 -1;08047 -2;08201 -2;11427 -2;11685 -2;11460 -1;11736 -1;11\
    887 -1;11926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01785 P002.0769;04441 P002.0905;04477 P002.0881;08027 P002.0898;08161 P002.0883;08047 P002.090\
    6;08201 P002.0885;11427 P002.0900;11685 P002.0887;08047 P002.0907;08201 P002.0889;11427 P002.0\
    902;11685 P002.0891;11460 P002.0908;11736 P002.0893;11887 P002.0904;11926 R000.0005"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (165623) 67108864, degreeTerms% "01782 1;0178\
    9 -1;04398 -1;04477 -1;07915 -1;08161 -1;07986 -2;08201 -2;11345 -2;11685 -2;11399 -1;1173\
    6 -1;11862 -1;11926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01789 P002.0769;04398 P002.0880;04477 P002.0881;07915 P002.0882;08161 P002.0883;07986 P002.088\
    4;08201 P002.0885;11345 P002.0886;11685 P002.0887;07986 P002.0888;08201 P002.0889;11345 P002.0\
    890;11685 P002.0891;11399 P002.0892;11736 P002.0893;11862 R000.0006;11926 R000.0005"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-434465) 67108864, degreeTerms% "01782 1;01784 -\
    1;07501 -1;08027 -1;07915 -1;08161 -1;11000 -2;11427 -2;11345 -2;11685 -2;11791 -1;11887 -1;11\
    862 -1;11926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01784 P002.0769;07501 P002.0897;07915 P002.0882;08027 P002.0898;08161 P002.0883;11000 P002.089\
    9;11345 P002.0886;11427 P002.0900;11685 P002.0887;11000 P002.0901;11345 P002.0890;11427 P002.0\
    902;11685 P002.0891;11791 P002.0903;11862 R000.0006;11887 P002.0904;11926 R000.0005"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01782 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-40931) 67108864, degreeTerms% "01782 1;0178\
    3 -1;07533 -1;08047 -1;07986 -1;08201 -1;11000 -1;11427 -1;11345 -1;11685 -1;11051 -1;1146\
    0 -1;11399 -1;11736 -1;11791 -1;11887 -1;11862 -1;11926 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01783 P002.0909;07533 P002.0910;07986 P002.0884;08047 P002.0906;08201 P002.0885;11000 P002.089\
    9;11345 P002.0886;11427 P002.0900;11685 P002.0887;11051 P002.0911;11399 P002.0892;11460 P002.0\
    908;11736 P002.0893;11791 P002.0903;11862 R000.0006;11887 P002.0904;11926 R000.0005"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-40931) 67108864, degreeTerms% "01782 1;0178\
    3 -1;07533 -1;08047 -1;07986 -1;08201 -1;11000 -1;11427 -1;11345 -1;11685 -1;11051 -1;1146\
    0 -1;11399 -1;11736 -1;11791 -1;11887 -1;11862 -1;11926 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1821221) 67108864, degreeTerms% "04436 1;04441 \
    -1;16087 -1;16128 -1;17229 -1;17444 -1;17232 -2;17448 -2;19326 -2;19886 -2;19331 -1;19891 -1;2\
    0927 -1;21086 -1;17512 -1;17619 -1;20351 -1;20645 -1;20355 -2;20649 -2;21250 -2;21378 -2;2125\
    6 -1;21384 -1;21475 -1;21520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04441 P002.0880;16087 P006.2106;16128 P006.2107;17229 P006.2108;17444 P006.2109;17232 P006.211\
    0;17448 P006.2111;19326 P006.2112;19886 P006.2113;17232 P006.2114;17448 P006.2115;19326 P006.2\
    116;19886 P006.2117;19331 P006.2118;19891 P006.2119;20927 P006.2120;21086 P006.2121;17512 P006\
    .2122;17619 P006.2123;20351 P006.2124;20645 P006.2125;20355 P006.2126;20649 P006.2127;21250 P0\
    06.2128;21378 P006.2129;20355 P006.2130;20649 P006.2131;21250 P006.2132;21378 P006.2133;21256 \
    P006.2134;21384 P006.2135;21475 P006.2136;21520 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (428191) 67108864, degreeTerms% "04436 1;0444\
    0 -1;16100 -1;16128 -1;17380 -1;17444 -1;17387 -2;17448 -2;19793 -2;19886 -2;19798 -1;1989\
    1 -1;21062 -1;21086 -1;17562 -1;17619 -1;20539 -1;20645 -1;20543 -2;20649 -2;21338 -2;2137\
    8 -2;21344 -1;21384 -1;21495 -1;21520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04440 P002.0880;16100 P006.2170;16128 P006.2107;17380 P006.2139;17444 P006.2109;17387 P006.214\
    0;17448 P006.2111;19793 P006.2141;19886 P006.2113;17387 P006.2142;17448 P006.2115;19793 P006.2\
    143;19886 P006.2117;19798 P006.2144;19891 P006.2119;21062 P006.2145;21086 P006.2121;17562 P006\
    .2171;17619 P006.2123;20539 P006.2147;20645 P006.2125;20543 P006.2148;20649 P006.2127;21338 P0\
    06.2149;21378 P006.2129;20543 P006.2150;20649 P006.2131;21338 P006.2151;21378 P006.2133;21344 \
    P006.2152;21384 P006.2135;21495 P006.2153;21520 P006.2137"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (591859) 67108864, degreeTerms% "04436 1;04439 -\
    1;17104 -1;17229 -1;17380 -1;17444 -1;19250 -2;19326 -2;19793 -2;19886 -2;20908 -1;20927 -1;21\
    062 -1;21086 -1;20264 -1;20351 -1;20539 -1;20645 -1;21216 -2;21250 -2;21338 -2;21378 -2;21441 \
    -1;21475 -1;21495 -1;21520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04439 P002.0880;17104 P006.2155;17229 P006.2108;17380 P006.2139;17444 P006.2109;19250 P006.215\
    6;19326 P006.2112;19793 P006.2141;19886 P006.2113;19250 P006.2157;19326 P006.2116;19793 P006.2\
    143;19886 P006.2117;20908 P006.2158;20927 P006.2120;21062 P006.2145;21086 P006.2121;20264 P006\
    .2159;20351 P006.2124;20539 P006.2147;20645 P006.2125;21216 P006.2160;21250 P006.2128;21338 P0\
    06.2149;21378 P006.2129;21216 P006.2161;21250 P006.2132;21338 P006.2151;21378 P006.2133;21441 \
    P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-100215) 16777216, degreeTerms% "04436 1;04\
    438 -1;17107 -1;17232 -1;17387 -1;17448 -1;19250 -1;19326 -1;19793 -1;19886 -1;19255 -1;19\
    331 -1;19798 -1;19891 -1;20908 -1;20927 -1;21062 -1;21086 -1;20268 -1;20355 -1;20543 -1;20\
    649 -1;21216 -1;21250 -1;21338 -1;21378 -1;21222 -1;21256 -1;21344 -1;21384 -1;21441 -1;21\
    475 -1;21495 -1;21520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04438 P006.2167;17107 P006.2168;17232 P006.2110;17387 P006.2140;17448 P006.2111;19250 P006.215\
    6;19326 P006.2112;19793 P006.2141;19886 P006.2113;19255 P006.2169;19331 P006.2118;19798 P006.2\
    144;19891 P006.2119;20908 P006.2158;20927 P006.2120;21062 P006.2145;21086 P006.2121;20268 P006\
    .2164;20355 P006.2126;20543 P006.2148;20649 P006.2127;21216 P006.2160;21250 P006.2128;21338 P0\
    06.2149;21378 P006.2129;21222 P006.2166;21256 P006.2134;21344 P006.2152;21384 P006.2135;21441 \
    P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-100215) 16777216, degreeTerms% "04436 1;04\
    438 -1;17107 -1;17232 -1;17387 -1;17448 -1;19250 -1;19326 -1;19793 -1;19886 -1;19255 -1;19\
    331 -1;19798 -1;19891 -1;20908 -1;20927 -1;21062 -1;21086 -1;20268 -1;20355 -1;20543 -1;20\
    649 -1;21216 -1;21250 -1;21338 -1;21378 -1;21222 -1;21256 -1;21344 -1;21384 -1;21441 -1;21\
    475 -1;21495 -1;21520 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04436 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2579) 8388608, degreeTerms% "04436 1;0443\
    7 -1;17479 -1;17512 -1;17562 -1;17619 -1;20264 -1;20351 -1;20539 -1;20645 -1;20268 -2;2035\
    5 -2;20543 -2;20649 -2;21216 -2;21250 -2;21338 -2;21378 -2;21222 -1;21256 -1;21344 -1;2138\
    4 -1;21441 -1;21475 -1;21495 -1;21520 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04437 P002.0880;17479 P006.2163;17512 P006.2122;17562 P006.2171;17619 P006.2123;20264 P006.215\
    9;20351 P006.2124;20539 P006.2147;20645 P006.2125;20268 P006.2164;20355 P006.2126;20543 P006.2\
    148;20649 P006.2127;21216 P006.2160;21250 P006.2128;21338 P006.2149;21378 P006.2129;20268 P006\
    .2165;20355 P006.2130;20543 P006.2150;20649 P006.2131;21216 P006.2161;21250 P006.2132;21338 P0\
    06.2151;21378 P006.2133;21222 P006.2166;21256 P006.2134;21344 P006.2152;21384 P006.2135;21441 \
    P006.2162;21475 P006.2136;21495 P006.2153;21520 P006.2137"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-51767) 4194304, degreeTerms% "01798 1;0180\
    1 -1;04447 -1;04482 -1;08034 -2;08173 -2;11433 -1;11691 -1;08053 -1;08206 -1;11440 -2;1169\
    8 -2;11893 -1;11931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01801 P002.0769;04447 P002.0905;04482 P002.0881;08034 P002.0898;08173 P002.0883;08034 P002.090\
    6;08173 P002.0885;11433 P002.0900;11691 P002.0887;08053 P002.0907;08206 P002.0889;11440 P002.0\
    902;11698 P002.0891;11440 P002.0908;11698 P002.0893;11893 P002.0904;11931 R000.0005"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (156691) 33554432, degreeTerms% "01798 1;01805 -\
    1;04404 -1;04482 -1;07928 -2;08173 -2;11351 -1;11691 -1;07992 -1;08206 -1;11358 -2;11698 -2;11\
    867 -1;11931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01805 P002.0769;04404 P002.0880;04482 P002.0881;07928 P002.0882;08173 P002.0883;07928 P002.088\
    4;08173 P002.0885;11351 P002.0886;11691 P002.0887;07992 P002.0888;08206 P002.0889;11358 P002.0\
    890;11698 P002.0891;11358 P002.0892;11698 P002.0893;11867 R000.0006;11931 R000.0005"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (100697) 67108864, degreeTerms% "01798 1;0180\
    0 -1;07508 -1;08034 -1;07928 -1;08173 -1;11006 -1;11433 -1;11351 -1;11691 -1;11013 -1;1144\
    0 -1;11358 -1;11698 -1;11797 -1;11893 -1;11867 -1;11931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01800 P002.0912;07508 P002.0897;07928 P002.0882;08034 P002.0898;08173 P002.0883;11006 P002.089\
    9;11351 P002.0886;11433 P002.0900;11691 P002.0887;11013 P002.0901;11358 P002.0890;11440 P002.0\
    902;11698 P002.0891;11797 P002.0903;11867 R000.0006;11893 P002.0904;11931 R000.0005"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (100697) 67108864, degreeTerms% "01798 1;0180\
    0 -1;07508 -1;08034 -1;07928 -1;08173 -1;11006 -1;11433 -1;11351 -1;11691 -1;11013 -1;1144\
    0 -1;11358 -1;11698 -1;11797 -1;11893 -1;11867 -1;11931 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨127, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01798 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1638795) 67108864, degreeTerms% "01798 1;01799 \
    -1;07539 -1;08053 -1;07992 -1;08206 -1;11013 -2;11440 -2;11358 -2;11698 -2;11797 -1;11893 -1;1\
    1867 -1;11931 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01799 P002.0769;07539 P002.0913;07992 P002.0888;08053 P002.0907;08206 P002.0889;11013 P002.090\
    1;11358 P002.0890;11440 P002.0902;11698 P002.0891;11013 P002.0911;11358 P002.0892;11440 P002.0\
    908;11698 P002.0893;11797 P002.0903;11867 R000.0006;11893 P002.0904;11931 R000.0005"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00127.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-6993) 8388608, degreeTerms% "04442 1;04447 \
    -1;16088 -1;16129 -1;17230 -2;17446 -2;19327 -1;19887 -1;17233 -1;17449 -1;19328 -2;19888 \
    -2;20928 -1;21087 -1;17513 -1;17620 -1;20352 -2;20646 -2;21251 -1;21379 -1;20356 -1;20650 \
    -1;21252 -2;21380 -2;21476 -1;21521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04447 P002.0880;16088 P006.2106;16129 P006.2107;17230 P006.2108;17446 P006.2109;17230 P006.211\
    0;17446 P006.2111;19327 P006.2112;19887 P006.2113;17233 P006.2114;17449 P006.2115;19328 P006.2\
    116;19888 P006.2117;19328 P006.2118;19888 P006.2119;20928 P006.2120;21087 P006.2121;17513 P006\
    .2122;17620 P006.2123;20352 P006.2124;20646 P006.2125;20352 P006.2126;20646 P006.2127;21251 P0\
    06.2128;21379 P006.2129;20356 P006.2130;20650 P006.2131;21252 P006.2132;21380 P006.2133;21252 \
    P006.2134;21380 P006.2135;21476 P006.2136;21521 P006.2137"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At0
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-490327) 33554432, degreeTerms% "04442 1;04446 -\
    1;16101 -1;16129 -1;17382 -2;17446 -2;19794 -1;19887 -1;17388 -1;17449 -1;19795 -2;19888 -2;21\
    063 -1;21087 -1;17563 -1;17620 -1;20540 -2;20646 -2;21339 -1;21379 -1;20544 -1;20650 -1;21340 \
    -2;21380 -2;21496 -1;21521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04446 P002.0880;16101 P006.2170;16129 P006.2107;17382 P006.2139;17446 P006.2109;17382 P006.214\
    0;17446 P006.2111;19794 P006.2141;19887 P006.2113;17388 P006.2142;17449 P006.2115;19795 P006.2\
    143;19888 P006.2117;19795 P006.2144;19888 P006.2119;21063 P006.2145;21087 P006.2121;17563 P006\
    .2171;17620 P006.2123;20540 P006.2147;20646 P006.2125;20540 P006.2148;20646 P006.2127;21339 P0\
    06.2149;21379 P006.2129;20544 P006.2150;20650 P006.2131;21340 P006.2151;21380 P006.2133;21340 \
    P006.2152;21380 P006.2135;21496 P006.2153;21521 P006.2137"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At1
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-125001) 67108864, degreeTerms% "04442 1;04445 -\
    1;17105 -1;17230 -1;17382 -1;17446 -1;19251 -1;19327 -1;19794 -1;19887 -1;19252 -1;19328 -1;19\
    795 -1;19888 -1;20909 -1;20928 -1;21063 -1;21087 -1;20265 -1;20352 -1;20540 -1;20646 -1;21217 \
    -1;21251 -1;21339 -1;21379 -1;21218 -1;21252 -1;21340 -1;21380 -1;21442 -1;21476 -1;21496 -1;2\
    1521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04445 P006.2176;17105 P006.2155;17230 P006.2108;17382 P006.2139;17446 P006.2109;19251 P006.215\
    6;19327 P006.2112;19794 P006.2141;19887 P006.2113;19252 P006.2157;19328 P006.2116;19795 P006.2\
    143;19888 P006.2117;20909 P006.2158;20928 P006.2120;21063 P006.2145;21087 P006.2121;20265 P006\
    .2159;20352 P006.2124;20540 P006.2147;20646 P006.2125;21217 P006.2160;21251 P006.2128;21339 P0\
    06.2149;21379 P006.2129;21218 P006.2161;21252 P006.2132;21340 P006.2151;21380 P006.2133;21442 \
    P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At2
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-125001) 67108864, degreeTerms% "04442 1;04445 -\
    1;17105 -1;17230 -1;17382 -1;17446 -1;19251 -1;19327 -1;19794 -1;19887 -1;19252 -1;19328 -1;19\
    795 -1;19888 -1;20909 -1;20928 -1;21063 -1;21087 -1;20265 -1;20352 -1;20540 -1;20646 -1;21217 \
    -1;21251 -1;21339 -1;21379 -1;21218 -1;21252 -1;21340 -1;21380 -1;21442 -1;21476 -1;21496 -1;2\
    1521 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-296197) 16777216, degreeTerms% "04442 1;04444 -\
    1;17108 -1;17233 -1;17388 -1;17449 -1;19252 -2;19328 -2;19795 -2;19888 -2;20909 -1;20928 -1;21\
    063 -1;21087 -1;20269 -1;20356 -1;20544 -1;20650 -1;21218 -2;21252 -2;21340 -2;21380 -2;21442 \
    -1;21476 -1;21496 -1;21521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04444 P002.0880;17108 P006.2177;17233 P006.2114;17388 P006.2142;17449 P006.2115;19252 P006.215\
    7;19328 P006.2116;19795 P006.2143;19888 P006.2117;19252 P006.2169;19328 P006.2118;19795 P006.2\
    144;19888 P006.2119;20909 P006.2158;20928 P006.2120;21063 P006.2145;21087 P006.2121;20269 P006\
    .2165;20356 P006.2130;20544 P006.2150;20650 P006.2131;21218 P006.2161;21252 P006.2132;21340 P0\
    06.2151;21380 P006.2133;21218 P006.2166;21252 P006.2134;21340 P006.2152;21380 P006.2135;21442 \
    P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At4
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨255, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04442 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-444121) 67108864, degreeTerms% "04442 1;04443 -\
    1;17480 -1;17513 -1;17563 -1;17620 -1;20265 -2;20352 -2;20540 -2;20646 -2;21217 -1;21251 -1;21\
    339 -1;21379 -1;20269 -1;20356 -1;20544 -1;20650 -1;21218 -2;21252 -2;21340 -2;21380 -2;21442 \
    -1;21476 -1;21496 -1;21521 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04443 P002.0880;17480 P006.2163;17513 P006.2122;17563 P006.2171;17620 P006.2123;20265 P006.215\
    9;20352 P006.2124;20540 P006.2147;20646 P006.2125;20265 P006.2164;20352 P006.2126;20540 P006.2\
    148;20646 P006.2127;21217 P006.2160;21251 P006.2128;21339 P006.2149;21379 P006.2129;20269 P006\
    .2165;20356 P006.2130;20544 P006.2150;20650 P006.2131;21218 P006.2161;21252 P006.2132;21340 P0\
    06.2151;21380 P006.2133;21218 P006.2166;21252 P006.2134;21340 P006.2152;21380 P006.2135;21442 \
    P006.2162;21476 P006.2136;21496 P006.2153;21521 P006.2137"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4Mask255At5
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1937888450701730636500308849283809137)
    48576533260022579878717058408018608128, degreeTerms%
    "04448 1;04452 -1;16108 -1;16130 -1;17568 -1;17623 -1;17579 -3;17630 -3;20696 -3;20764 -3;2070\
    4 -3;20772 -3;21422 -3;21484 -3;21430 -1;21492 -1;21529 -1;21546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04452 P002.0837;16108 R000.0007;16130 R000.0008;17568 R000.0009;17623 R000.0010;17579 R000.001\
    1;17630 R000.0012;20696 R000.0013;20764 R000.0014;17579 R000.0015;17630 R000.0016;20696 R000.0\
    017;20764 R000.0018;20704 R000.0019;20772 R000.0020;21422 R000.0021;21484 R000.0022;17579 R000\
    .0023;17630 R000.0024;20696 R000.0025;20764 R000.0026;20704 R000.0027;20772 R000.0028;21422 R0\
    00.0029;21484 R000.0030;20704 R000.0031;20772 R000.0032;21422 R000.0033;21484 R000.0034;21430 \
    R000.0035;21492 R000.0036;21529 R000.0037;21546 R000.0038"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4Mask510At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-885202470583818612600513630049)
    20282409603651670423947251286016, degreeTerms%
    "04448 1;04451 -1;16115 -1;16130 -1;17585 -1;17623 -1;17588 -3;17630 -3;20710 -3;20764 -3;2071\
    5 -3;20772 -3;21434 -3;21484 -3;21439 -1;21492 -1;21535 -1;21546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04451 P002.0837;16115 R000.0039;16130 R000.0008;17585 R000.0040;17623 R000.0010;17588 R000.004\
    1;17630 R000.0012;20710 R000.0042;20764 R000.0014;17588 R000.0043;17630 R000.0016;20710 R000.0\
    044;20764 R000.0018;20715 R000.0045;20772 R000.0020;21434 R000.0046;21484 R000.0022;17588 R000\
    .0047;17630 R000.0024;20710 R000.0048;20764 R000.0026;20715 R000.0049;20772 R000.0028;21434 R0\
    00.0050;21484 R000.0030;20715 R000.0051;20772 R000.0032;21434 R000.0052;21484 R000.0034;21439 \
    R000.0053;21492 R000.0036;21535 R000.0054;21546 R000.0038"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.More.x4Mask510At1
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3153086512936056933557846488187548145)
    48576533260022579878717058408018608128, degreeTerms%
    "04448 1;04450 -1;17516 -1;17568 -1;17585 -1;17623 -1;20656 -3;20696 -3;20710 -3;20764 -3;2138\
    6 -3;21422 -3;21434 -3;21484 -3;21522 -1;21529 -1;21535 -1;21546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04450 P002.0837;17516 R000.0055;17568 R000.0009;17585 R000.0040;17623 R000.0010;20656 R000.005\
    6;20696 R000.0013;20710 R000.0042;20764 R000.0014;20656 R000.0057;20696 R000.0017;20710 R000.0\
    044;20764 R000.0018;21386 R000.0058;21422 R000.0021;21434 R000.0046;21484 R000.0022;20656 R000\
    .0059;20696 R000.0025;20710 R000.0048;20764 R000.0026;21386 R000.0060;21422 R000.0029;21434 R0\
    00.0050;21484 R000.0030;21386 R000.0061;21422 R000.0033;21434 R000.0052;21484 R000.0034;21522 \
    R000.0062;21529 R000.0037;21535 R000.0054;21546 R000.0038"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4Mask510At2
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04448 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1327898993087417453650900966741822379)
    48576533260022579878717058408018608128, degreeTerms%
    "04448 1;04449 -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;\
      20664 -2;20704 -2;20715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -\
      1;21439 -1;21492 -1;21522 -1;21529 -1;21535 -1;21546 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04449 R000.0063;17521 R000.0064;17579 R000.0011;17588 R000.0041;17630 R000.0012;20656 R000.005\
    6;20696 R000.0013;20710 R000.0042;20764 R000.0014;20664 R000.0065;20704 R000.0019;20715 R000.0\
    045;20772 R000.0020;21386 R000.0058;21422 R000.0021;21434 R000.0046;21484 R000.0022;20664 R000\
    .0066;20704 R000.0027;20715 R000.0049;20772 R000.0028;21386 R000.0060;21422 R000.0029;21434 R0\
    00.0050;21484 R000.0030;21394 R000.0067;21430 R000.0035;21439 R000.0053;21492 R000.0036;21522 \
    R000.0062;21529 R000.0037;21535 R000.0054;21546 R000.0038"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.More.x4Mask510At3
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-917251) 33554432, degreeTerms% "04448 1;04449 \
    -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;20664 -2;20704 -2;2\
    0715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -1;21439 -1;21492 -1;2152\
    2 -1;21529 -1;21535 -1;21546 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-917251) 33554432, degreeTerms% "04448 1;04449 \
    -1;17521 -1;17579 -1;17588 -1;17630 -1;20656 -1;20696 -1;20710 -1;20764 -1;20664 -2;20704 -2;2\
    0715 -2;20772 -2;21386 -2;21422 -2;21434 -2;21484 -2;21394 -1;21430 -1;21439 -1;21492 -1;2152\
    2 -1;21529 -1;21535 -1;21546 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (226773794467482527718331751656669849)
    13856374333745918986868891555570122752, degreeTerms%
    "04453 1;04457 -1;16109 -1;16131 -1;17570 -2;17625 -2;20697 -1;20765 -1;17580 -2;17631 -2;2069\
    8 -4;20766 -4;21423 -2;21485 -2;20705 -1;20773 -1;21424 -2;21486 -2;21530 -1;21547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04457 P002.0837;16109 R000.0007;16131 R000.0008;17570 R000.0009;17625 R000.0010;17570 R000.001\
    1;17625 R000.0012;20697 R000.0013;20765 R000.0014;17580 R000.0015;17631 R000.0016;20698 R000.0\
    017;20766 R000.0018;20698 R000.0019;20766 R000.0020;21423 R000.0021;21485 R000.0022;17580 R000\
    .0023;17631 R000.0024;20698 R000.0025;20766 R000.0026;20698 R000.0027;20766 R000.0028;21423 R0\
    00.0029;21485 R000.0030;20705 R000.0031;20773 R000.0032;21424 R000.0033;21486 R000.0034;21424 \
    R000.0035;21486 R000.0036;21530 R000.0037;21547 R000.0038"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4Mask510At0
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03248
end
end
end
