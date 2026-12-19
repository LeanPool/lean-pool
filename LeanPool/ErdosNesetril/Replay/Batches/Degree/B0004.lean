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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeDirect
public import LeanPool.ErdosNesetril.Replay.Keys.P000
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P020

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0004 -/
section
/- ENReplay.Batches.Degree.B0004 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows00256




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00823 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1924023) 67108864, degreeTerms% "00823 1;00824 -\
    1;04706 -1;04795 -1;05019 -1;05311 -1;05421 -1;05588 -1;06263 -1;06515 -1;07044 -1;07162 -1;07\
    445 -1;07535 -1;07601 -1;07685 -1;07848 -1;08048 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00824 P001.0484;04706 P001.0485;04795 P001.0486;05019 P001.0487;05311 P001.0488;05421 P001.048\
    9;05588 P001.0490;06263 P001.0491;06515 P001.0492;07044 P001.0493;07162 P001.0494;07445 P001.0\
    495;07535 P001.0496;07601 P001.0497;07685 P001.0498;07848 P001.0499;08048 P001.0500"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4155515) 33554432, degreeTerms% "00256 1;00262 \
    -1;00854 -1;01266 -1;01403 -1;02196 -1;01927 -1;02191 -1;02766 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00262 P001.0464;00854 P001.0465;01266 P001.0453;01927 P001.0461;02191 P001.0455;01403 P001.046\
    6;02196 P001.0457;02766 P001.0463;03080 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1684803) 33554432, degreeTerms% "00256 1;00266 \
    -1;00849 -1;01266 -1;01932 -1;02196 -1;01394 -1;02191 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00266 P001.0451;00849 P001.0452;01266 P001.0453;01394 P001.0454;02191 P001.0455;01932 P001.045\
    6;02196 P001.0457;02754 P001.0458;03080 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (5716117) 33554432, degreeTerms% "00256 1;00257 -\
    1;01062 -1;01403 -1;01932 -1;02196 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00257 P001.0464;01062 P001.0474;01932 P001.0456;01403 P001.0466;02196 P001.0457;02542 P001.047\
    6;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00256 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-22613215) 33554432, degreeTerms% "00256 1;0025\
    9 -1;01058 -1;01927 -1;01394 -1;02191 -1;02542 -1;02766 -1;02754 -1;03080 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00259 P001.0464;01058 P001.0475;01394 P001.0454;01927 P001.0461;02191 P001.0455;02542 P001.047\
    6;02754 P001.0458;02766 P001.0463;03080 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2084372095689225907902062717047813)
    3833375415090165710126030493057024, degreeTerms%
    "00839 1;00854 -1;03823 -1;04043 -1;04109 -1;04613 -1;04802 -1;05325 -1;05609 -1;06543 -1;0482\
    2 -1;05353 -1;05637 -1;06578 -1;07182 -1;07552 -1;07700 -1;08054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00854 P001.0452;03823 P001.0501;04043 P001.0502;04109 P001.0503;04613 P001.0504;04802 P001.048\
    6;05325 P001.0488;05609 P001.0490;06543 P001.0492;04822 P001.0505;05353 P001.0506;05637 P001.0\
    507;06578 P001.0508;07182 P001.0494;07552 P001.0496;07700 P001.0498;08054 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-403980962310521566178194491437143)
    3833375415090165710126030493057024, degreeTerms%
    "00839 1;00849 -1;03893 -1;04043 -1;04525 -1;04613 -1;05030 -1;05325 -1;06291 -1;06543 -1;0505\
    1 -1;05353 -1;06326 -1;06578 -1;07462 -1;07552 -1;07854 -1;08054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00849 P001.0452;03893 P001.0509;04043 P001.0502;04525 P001.0510;04613 P001.0504;05030 P001.048\
    7;05325 P001.0488;06291 P001.0491;06543 P001.0492;05051 P001.0511;05353 P001.0506;06326 P001.0\
    512;06578 P001.0508;07462 P001.0495;07552 P001.0496;07854 P001.0499;08054 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3070749) 67108864, degreeTerms% "00839 1;00845 \
    -1;03935 -1;04109 -1;04525 -1;04613 -1;05435 -1;05609 -1;06291 -1;06543 -1;05459 -1;05637 -1;0\
    6326 -1;06578 -1;07616 -1;07700 -1;07854 -1;08054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00845 P001.0452;03935 P001.0513;04109 P001.0503;04525 P001.0510;04613 P001.0504;05435 P001.048\
    9;05609 P001.0490;06291 P001.0491;06543 P001.0492;05459 P001.0514;05637 P001.0507;06326 P001.0\
    512;06578 P001.0508;07616 P001.0497;07700 P001.0498;07854 P001.0499;08054 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (5810885) 33554432, degreeTerms% "00839 1;00842 -\
    1;04720 -1;04802 -1;05030 -1;05325 -1;05435 -1;05609 -1;06291 -1;06543 -1;07064 -1;07182 -1;07\
    462 -1;07552 -1;07616 -1;07700 -1;07854 -1;08054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00842 P001.0452;04720 P001.0485;04802 P001.0486;05030 P001.0487;05325 P001.0488;05435 P001.048\
    9;05609 P001.0490;06291 P001.0491;06543 P001.0492;07064 P001.0493;07182 P001.0494;07462 P001.0\
    495;07552 P001.0496;07616 P001.0497;07700 P001.0498;07854 P001.0499;08054 P001.0500"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00839 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3008583) 16777216, degreeTerms% "00839 1;00840 -\
    1;04732 -1;04822 -1;05051 -1;05353 -1;05459 -1;05637 -1;06326 -1;06578 -1;07064 -1;07182 -1;07\
    462 -1;07552 -1;07616 -1;07700 -1;07854 -1;08054 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00840 P001.0452;04732 P001.0515;04822 P001.0505;05051 P001.0511;05353 P001.0506;05459 P001.051\
    4;05637 P001.0507;06326 P001.0512;06578 P001.0508;07064 P001.0493;07182 P001.0494;07462 P001.0\
    495;07552 P001.0496;07616 P001.0497;07700 P001.0498;07854 P001.0499;08054 P001.0500"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;0000\
    2 -1;00027 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 \
    -1;00017 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4265115) 67108864, degreeTerms% "00014 1;0001\
    5 -1;00231 -1;00405 -1;00472 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00015 P001.0442;00231 P001.0450;00405 P001.0472;00472 P001.0446;00577 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-185343) 16777216, degreeTerms% "00014 1;00029 \
    -1;00115 -1;00405 -1;00271 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00029 P001.0442;00115 P001.0471;00271 P001.0445;00405 P001.0472;00577 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00014 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-315033) 16777216, degreeTerms% "00014 1;00019 \
    -1;00163 -1;00472 -1;00271 -1;00577 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00019 P001.0442;00163 P001.0444;00271 P001.0445;00472 P001.0446;00577 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-34541) 8388608, degreeTerms% "00225 1;0023\
    1 -1;00871 -1;01248 -1;01424 -1;02254 -1;01908 -1;02155 -1;02779 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00231 P001.0464;00871 P001.0465;01248 P001.0453;01908 P001.0461;02155 P001.0516;01424 P001.046\
    6;02254 P001.0457;02779 P001.0517;03061 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00272




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-519383) 33554432, degreeTerms% "00225 1;00241 -\
    1;00812 -1;01248 -1;01969 -1;02254 -1;01375 -1;02155 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00241 P001.0464;00812 P001.0452;01248 P001.0453;01375 P001.0518;02155 P001.0516;01969 P001.045\
    6;02254 P001.0457;02720 P001.0458;03061 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4107581) 67108864, degreeTerms% "00225 1;00226 -\
    1;01007 -1;01424 -1;01969 -1;02254 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00226 P001.0464;01007 P001.0474;01969 P001.0456;01424 P001.0466;02254 P001.0457;02514 P001.046\
    7;02720 P001.0458;02779 P001.0517;03061 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00225 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-6066445) 67108864, degreeTerms% "00225 1;00228 \
    -1;01079 -1;01908 -1;01375 -1;02155 -1;02514 -1;02779 -1;02720 -1;03061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00228 P001.0464;01079 P001.0460;01375 P001.0518;01908 P001.0461;02155 P001.0516;02514 P001.046\
    7;02720 P001.0458;02779 P001.0517;03061 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1240083951441832689294384210317)
    5070602400912917605986812821504, degreeTerms%
    "00860 1;00871 -1;03829 -1;04062 -1;04116 -1;04631 -1;04834 -2;05388 -2;05679 -2;06648 -2;0720\
    9 -1;07559 -1;07707 -1;08061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00871 P001.0452;03829 P001.0501;04062 P001.0502;04116 P001.0503;04631 P001.0504;04834 P001.048\
    6;05388 P001.0488;05679 P001.0490;06648 P001.0492;04834 P001.0505;05388 P001.0506;05679 P001.0\
    507;06648 P001.0508;07209 P001.0494;07559 P001.0496;07707 P001.0498;08061 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-356419) 67108864, degreeTerms% "00860 1;00867 -\
    1;03882 -1;04062 -1;04538 -1;04631 -1;05044 -2;05388 -2;06396 -2;06648 -2;07469 -1;07559 -1;07\
    861 -1;08061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00867 P001.0452;03882 P001.0519;04062 P001.0502;04538 P001.0510;04631 P001.0504;05044 P001.052\
    0;05388 P001.0488;06396 P001.0491;06648 P001.0492;05044 P001.0521;05388 P001.0506;06396 P001.0\
    512;06648 P001.0508;07469 P001.0495;07559 P001.0496;07861 P001.0499;08061 P001.0500"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2760359) 33554432, degreeTerms% "00860 1;00864 -\
    1;03949 -1;04116 -1;04538 -1;04631 -1;05478 -2;05679 -2;06396 -2;06648 -2;07623 -1;07707 -1;07\
    861 -1;08061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00864 P001.0452;03949 P001.0513;04116 P001.0503;04538 P001.0510;04631 P001.0504;05478 P001.048\
    9;05679 P001.0490;06396 P001.0491;06648 P001.0492;05478 P001.0514;05679 P001.0507;06396 P001.0\
    512;06648 P001.0508;07623 P001.0497;07707 P001.0498;07861 P001.0499;08061 P001.0500"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2975029) 67108864, degreeTerms% "00860 1;00861 -\
    1;04739 -1;04834 -1;05044 -1;05388 -1;05478 -1;05679 -1;06396 -1;06648 -1;07091 -1;07209 -1;07\
    469 -1;07559 -1;07623 -1;07707 -1;07861 -1;08061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00861 P001.0484;04739 P001.0522;04834 P001.0486;05044 P001.0520;05388 P001.0488;05478 P001.048\
    9;05679 P001.0490;06396 P001.0491;06648 P001.0492;07091 P001.0493;07209 P001.0494;07469 P001.0\
    495;07559 P001.0496;07623 P001.0497;07707 P001.0498;07861 P001.0499;08061 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00860 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2975029) 67108864, degreeTerms% "00860 1;00861 -\
    1;04739 -1;04834 -1;05044 -1;05388 -1;05478 -1;05679 -1;06396 -1;06648 -1;07091 -1;07209 -1;07\
    469 -1;07559 -1;07623 -1;07707 -1;07861 -1;08061 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00861 P001.0484;04739 P001.0522;04834 P001.0486;05044 P001.0520;05388 P001.0488;05478 P001.048\
    9;05679 P001.0490;06396 P001.0491;06648 P001.0492;07091 P001.0493;07209 P001.0494;07469 P001.0\
    495;07559 P001.0496;07623 P001.0497;07707 P001.0498;07861 P001.0499;08061 P001.0500"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1521411) 33554432, degreeTerms% "00078 1;00081 \
    -1;00299 -1;00534 -1;00605 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00081 P001.0443;00299 P001.0477;00534 P001.0478;00605 P001.0479;00687 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1966985) 67108864, degreeTerms% "00078 1;00087 \
    -1;00285 -1;00534 -1;00582 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00087 P001.0443;00285 P001.0481;00534 P001.0478;00582 P001.0482;00687 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00078 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-339331) 8388608, degreeTerms% "00078 1;00079 -\
    1;00453 -1;00605 -1;00582 -1;00687 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00079 P001.0443;00453 P001.0483;00582 P001.0482;00605 P001.0479;00687 P001.0480"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-523879) 16777216, degreeTerms% "00289 1;00299 \
    -1;00887 -1;01457 -1;01535 -1;02287 -1;02431 -1;02800 -1;02939 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00299 P001.0481;00887 P001.0523;01457 P001.0524;01535 P001.0525;02287 P001.0526;02431 P001.052\
    7;02800 P001.0528;02939 P001.0529;03350 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (143) 524288, degreeTerms% "00289 1;00295 -1;011\
    14 -1;01457 -1;02043 -1;02287 -1;02559 -1;02800 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00295 P001.0481;01114 P001.0531;01457 P001.0524;02043 P001.0532;02287 P001.0526;02559 P001.053\
    3;02800 P001.0528;03104 P001.0534;03350 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (92789) 16777216, degreeTerms% "00289 1;0029\
    2 -1;01177 -1;01535 -1;02043 -1;02287 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00292 P001.0481;01177 P001.0535;01535 P001.0525;02043 P001.0532;02287 P001.0526;02732 P001.053\
    6;02939 P001.0529;03104 P001.0534;03350 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00289 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2071) 2097152, degreeTerms% "00289 1;00290 -1;0\
    1964 -1;02431 -1;02559 -1;02800 -1;02732 -1;02939 -1;03104 -1;03350 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00290 P001.0481;01964 P001.0537;02431 P001.0527;02559 P001.0533;02800 P001.0528;02732 P001.053\
    6;02939 P001.0529;03104 P001.0534;03350 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1535043) 33554432, degreeTerms% "00876 1;0\
    0887 -1;03834 -1;04127 -1;04150 -1;04642 -1;04852 -2;05686 -2;05740 -2;06855 -2;07325 -1;0\
    7911 -1;07949 -1;08157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00887 P001.0523;03834 P001.0538;04127 P001.0539;04150 P001.0540;04642 P001.0541;04852 P001.054\
    2;05686 P001.0543;05740 P001.0544;06855 P001.0545;04852 P001.0546;05686 P001.0547;05740 P001.0\
    548;06855 P001.0549;07325 P001.0550;07911 P001.0551;07949 P001.0552;08157 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00288




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1536337) 33554432, degreeTerms% "00876 1;00883 \
    -1;03967 -1;04127 -1;04560 -1;04642 -1;05490 -2;05686 -2;06655 -2;06855 -2;07711 -1;07911 -1;0\
    8067 -1;08157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00883 P001.0523;03967 P001.0554;04127 P001.0539;04560 P001.0555;04642 P001.0541;05490 P001.055\
    6;05686 P001.0543;06655 P001.0557;06855 P001.0545;05490 P001.0558;05686 P001.0547;06655 P001.0\
    559;06855 P001.0549;07711 P001.0560;07911 P001.0551;08067 P001.0561;08157 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (537155) 16777216, degreeTerms% "00876 1;0088\
    0 -1;03998 -1;04150 -1;04560 -1;04642 -1;05581 -2;05740 -2;06655 -2;06855 -2;07749 -1;0794\
    9 -1;08067 -1;08157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00880 P001.0523;03998 P001.0562;04150 P001.0540;04560 P001.0555;04642 P001.0541;05581 P001.056\
    3;05740 P001.0544;06655 P001.0557;06855 P001.0545;05581 P001.0564;05740 P001.0548;06655 P001.0\
    559;06855 P001.0549;07749 P001.0565;07949 P001.0552;08067 P001.0561;08157 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1600461) 67108864, degreeTerms% "00876 1;00877 -\
    1;04782 -1;04852 -1;05490 -1;05686 -1;05581 -1;05740 -1;06655 -1;06855 -1;07215 -1;07325 -1;07\
    711 -1;07911 -1;07749 -1;07949 -1;08067 -1;08157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00877 P001.0566;04782 P001.0567;04852 P001.0542;05490 P001.0556;05686 P001.0543;05581 P001.056\
    3;05740 P001.0544;06655 P001.0557;06855 P001.0545;07215 P001.0568;07325 P001.0550;07711 P001.0\
    560;07911 P001.0551;07749 P001.0565;07949 P001.0552;08067 P001.0561;08157 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00876 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1600461) 67108864, degreeTerms% "00876 1;00877 -\
    1;04782 -1;04852 -1;05490 -1;05686 -1;05581 -1;05740 -1;06655 -1;06855 -1;07215 -1;07325 -1;07\
    711 -1;07911 -1;07749 -1;07949 -1;08067 -1;08157 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00877 P001.0566;04782 P001.0567;04852 P001.0542;05490 P001.0556;05686 P001.0543;05581 P001.056\
    3;05740 P001.0544;06655 P001.0557;06855 P001.0545;07215 P001.0568;07325 P001.0550;07711 P001.0\
    560;07911 P001.0551;07749 P001.0565;07949 P001.0552;08067 P001.0561;08157 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2493457) 33554432, degreeTerms% "00106 1;00110 \
    -1;00324 -1;00570 -2;00713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00110 P001.0443;00324 P001.0481;00570 P001.0478;00570 P001.0482;00713 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 \
    -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0569;00379 P001.0477;00570 P001.0478;00641 P001.0479;00713 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00106 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4083347) 67108864, degreeTerms% "00106 1;00107 \
    -1;00379 -1;00570 -1;00641 -1;00713 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0569;00379 P001.0477;00570 P001.0478;00641 P001.0479;00713 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (393225) 33554432, degreeTerms% "00317 1;0032\
    4 -1;00900 -1;01477 -2;02303 -1;02457 -1;02855 -2;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00324 P001.0481;00900 P001.0523;01477 P001.0524;01477 P001.0525;02303 P001.0526;02457 P001.052\
    7;02855 P001.0528;02855 P001.0570;03367 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;0032\
    0 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00320 P001.0571;01135 P001.0572;01477 P001.0524;02060 P001.0532;02303 P001.0526;02601 P001.057\
    3;02855 P001.0528;03121 P001.0534;03367 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (364989) 67108864, degreeTerms% "00317 1;0032\
    0 -1;01135 -1;01477 -1;02060 -1;02303 -1;02601 -1;02855 -1;03121 -1;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00320 P001.0571;01135 P001.0572;01477 P001.0524;02060 P001.0532;02303 P001.0526;02601 P001.057\
    3;02855 P001.0528;03121 P001.0534;03367 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00317 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1180853) 33554432, degreeTerms% "00317 1;0031\
    8 -1;01982 -1;02457 -1;02601 -2;02855 -2;03121 -1;03367 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00318 P001.0481;01982 P001.0537;02457 P001.0527;02601 P001.0573;02855 P001.0528;02601 P001.053\
    6;02855 P001.0570;03121 P001.0534;03367 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9626123) 33554432, degreeTerms% "00892 1;0090\
    0 -1;03839 -1;04132 -2;04647 -1;04863 -2;05705 -4;06862 -2;07331 -1;07917 -2;08163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00900 P001.0523;03839 P001.0538;04132 P001.0539;04132 P001.0540;04647 P001.0541;04863 P001.054\
    2;05705 P001.0543;05705 P001.0574;06862 P001.0545;04863 P001.0546;05705 P001.0547;05705 P001.0\
    575;06862 P001.0549;07331 P001.0550;07917 P001.0551;07917 P001.0552;08163 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (11495) 524288, degreeTerms% "00892 1;00896 -1;0\
    3973 -1;04132 -1;04566 -1;04647 -1;05504 -2;05705 -2;06662 -2;06862 -2;07717 -1;07917 -1;0807\
    3 -1;08163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00896 P001.0576;03973 P001.0554;04132 P001.0539;04566 P001.0555;04647 P001.0541;05504 P001.055\
    6;05705 P001.0543;06662 P001.0557;06862 P001.0545;05504 P001.0558;05705 P001.0547;06662 P001.0\
    559;06862 P001.0549;07717 P001.0560;07917 P001.0551;08073 P001.0561;08163 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (11495) 524288, degreeTerms% "00892 1;00896 -1;0\
    3973 -1;04132 -1;04566 -1;04647 -1;05504 -2;05705 -2;06662 -2;06862 -2;07717 -1;07917 -1;0807\
    3 -1;08163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00896 P001.0576;03973 P001.0554;04132 P001.0539;04566 P001.0555;04647 P001.0541;05504 P001.055\
    6;05705 P001.0543;06662 P001.0557;06862 P001.0545;05504 P001.0558;05705 P001.0547;06662 P001.0\
    559;06862 P001.0549;07717 P001.0560;07917 P001.0551;08073 P001.0561;08163 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-81063) 4194304, degreeTerms% "00892 1;0089\
    3 -1;04789 -1;04863 -1;05504 -2;05705 -2;06662 -1;06862 -1;07221 -1;07331 -1;07717 -2;0791\
    7 -2;08073 -1;08163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00893 P001.0566;04789 P001.0567;04863 P001.0542;05504 P001.0556;05705 P001.0543;05504 P001.056\
    3;05705 P001.0574;06662 P001.0557;06862 P001.0545;07221 P001.0568;07331 P001.0550;07717 P001.0\
    560;07917 P001.0551;07717 P001.0565;07917 P001.0552;08073 P001.0561;08163 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00892 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-81063) 4194304, degreeTerms% "00892 1;0089\
    3 -1;04789 -1;04863 -1;05504 -2;05705 -2;06662 -1;06862 -1;07221 -1;07331 -1;07717 -2;0791\
    7 -2;08073 -1;08163 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00893 P001.0566;04789 P001.0567;04863 P001.0542;05504 P001.0556;05705 P001.0543;05504 P001.056\
    3;05705 P001.0574;06662 P001.0557;06862 P001.0545;07221 P001.0568;07331 P001.0550;07717 P001.0\
    560;07917 P001.0551;07717 P001.0565;07917 P001.0552;08073 P001.0561;08163 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00304




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-389983) 33554432, degreeTerms% "00348 1;00358 -\
    1;00919 -1;01494 -1;01572 -1;02319 -1;02445 -1;02834 -1;02954 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00358 P001.0481;00919 P001.0523;01494 P001.0524;01572 P001.0525;02319 P001.0526;02445 P001.057\
    7;02834 P001.0528;02954 P001.0570;03387 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (105829) 4194304, degreeTerms% "00348 1;00354 -1;\
    01156 -1;01494 -1;02080 -1;02319 -1;02580 -1;02834 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00354 P001.0481;01156 P001.0572;01494 P001.0524;02080 P001.0532;02319 P001.0526;02580 P001.057\
    3;02834 P001.0528;03141 P001.0534;03387 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1065201) 67108864, degreeTerms% "00348 1;00351 \
    -1;01198 -1;01572 -1;02080 -1;02319 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00351 P001.0481;01198 P001.0535;01572 P001.0525;02080 P001.0532;02319 P001.0526;02656 P001.053\
    6;02954 P001.0570;03141 P001.0534;03387 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00348 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (261907) 16777216, degreeTerms% "00348 1;0034\
    9 -1;01874 -1;02445 -1;02580 -1;02834 -1;02656 -1;02954 -1;03141 -1;03387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00349 P001.0481;01874 P001.0537;02445 P001.0577;02580 P001.0573;02834 P001.0528;02656 P001.053\
    6;02954 P001.0570;03141 P001.0534;03387 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-13431619) 67108864, degreeTerms% "00904 1;0\
    0919 -1;03843 -1;04138 -1;04161 -1;04652 -1;04858 -1;05698 -1;05747 -1;06868 -1;04868 -1;0\
    5712 -1;05752 -1;06875 -1;07336 -1;07923 -1;07955 -1;08168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00919 P001.0523;03843 P001.0538;04138 P001.0539;04161 P001.0540;04652 P001.0541;04858 P001.057\
    8;05698 P001.0543;05747 P001.0574;06868 P001.0545;04868 P001.0546;05712 P001.0547;05752 P001.0\
    548;06875 P001.0549;07336 P001.0550;07923 P001.0551;07955 P001.0552;08168 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (567485) 67108864, degreeTerms% "00904 1;0091\
    4 -1;03979 -1;04138 -1;04571 -1;04652 -1;05497 -1;05698 -1;06668 -1;06868 -1;05511 -1;0571\
    2 -1;06675 -1;06875 -1;07723 -1;07923 -1;08078 -1;08168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00914 P001.0523;03979 P001.0554;04138 P001.0539;04571 P001.0555;04652 P001.0541;05497 P001.055\
    6;05698 P001.0543;06668 P001.0557;06868 P001.0545;05511 P001.0558;05712 P001.0547;06675 P001.0\
    559;06875 P001.0549;07723 P001.0560;07923 P001.0551;08078 P001.0561;08168 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5573047) 67108864, degreeTerms% "00904 1;00910 \
    -1;04004 -1;04161 -1;04571 -1;04652 -1;05546 -1;05747 -1;06668 -1;06868 -1;05588 -1;05752 -1;0\
    6675 -1;06875 -1;07755 -1;07955 -1;08078 -1;08168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00910 P001.0523;04004 P001.0562;04161 P001.0540;04571 P001.0555;04652 P001.0541;05546 P001.056\
    3;05747 P001.0574;06668 P001.0557;06868 P001.0545;05588 P001.0564;05752 P001.0548;06675 P001.0\
    559;06875 P001.0549;07755 P001.0565;07955 P001.0552;08078 P001.0561;08168 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1114817) 33554432, degreeTerms% "00904 1;00907 -\
    1;04757 -1;04858 -1;05497 -1;05698 -1;05546 -1;05747 -1;06668 -1;06868 -1;07226 -1;07336 -1;07\
    723 -1;07923 -1;07755 -1;07955 -1;08078 -1;08168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00907 P001.0523;04757 P001.0567;04858 P001.0578;05497 P001.0556;05698 P001.0543;05546 P001.056\
    3;05747 P001.0574;06668 P001.0557;06868 P001.0545;07226 P001.0568;07336 P001.0550;07723 P001.0\
    560;07923 P001.0551;07755 P001.0565;07955 P001.0552;08078 P001.0561;08168 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00904 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5698585) 67108864, degreeTerms% "00904 1;00905 \
    -1;04795 -1;04868 -1;05511 -1;05712 -1;05588 -1;05752 -1;06675 -1;06875 -1;07226 -1;07336 -1;0\
    7723 -1;07923 -1;07755 -1;07955 -1;08078 -1;08168 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00905 P001.0523;04795 P001.0579;04868 P001.0546;05511 P001.0558;05712 P001.0547;05588 P001.056\
    4;05752 P001.0548;06675 P001.0559;06875 P001.0549;07226 P001.0568;07336 P001.0550;07723 P001.0\
    560;07923 P001.0551;07755 P001.0565;07955 P001.0552;08078 P001.0561;08168 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2140605) 33554432, degreeTerms% "00093 1;00094 \
    -1;00393 -1;00556 -1;00650 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00094 P001.0443;00393 P001.0483;00556 P001.0482;00650 P001.0479;00700 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1228027) 67108864, degreeTerms% "00093 1;0010\
    2 -1;00311 -1;00556 -1;00547 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00102 P001.0443;00311 P001.0481;00547 P001.0478;00556 P001.0482;00700 P001.0480"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00093 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3522607) 67108864, degreeTerms% "00093 1;0009\
    7 -1;00370 -1;00650 -1;00547 -1;00700 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00097 P001.0443;00370 P001.0477;00547 P001.0478;00650 P001.0479;00700 P001.0480"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2179515) 67108864, degreeTerms% "00383 1;0039\
    3 -1;00936 -1;01514 -1;01593 -1;02339 -1;02472 -1;02897 -1;03015 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00393 P001.0481;00936 P001.0523;01514 P001.0524;01593 P001.0525;02339 P001.0526;02472 P001.052\
    7;02897 P001.0528;03015 P001.0529;03458 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1648269) 67108864, degreeTerms% "00383 1;0038\
    9 -1;01130 -1;01514 -1;02101 -1;02339 -1;02596 -1;02897 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00389 P001.0481;01130 P001.0531;01514 P001.0524;02101 P001.0532;02339 P001.0526;02596 P001.053\
    3;02897 P001.0528;03212 P001.0534;03458 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (858635) 67108864, degreeTerms% "00383 1;00386 -\
    1;01211 -1;01593 -1;02101 -1;02339 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00386 P001.0481;01211 P001.0580;01593 P001.0525;02101 P001.0532;02339 P001.0526;02745 P001.058\
    1;03015 P001.0529;03212 P001.0534;03458 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00383 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-5221357) 67108864, degreeTerms% "00383 1;0038\
    4 -1;02001 -1;02472 -1;02596 -1;02897 -1;02745 -1;03015 -1;03212 -1;03458 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00384 P001.0481;02001 P001.0537;02472 P001.0527;02596 P001.0533;02897 P001.0528;02745 P001.058\
    1;03015 P001.0529;03212 P001.0534;03458 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00304
end
end

/- ENReplay.Batches.Degree.B0005 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows00320




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-639263) 67108864, degreeTerms% "00925 1;00936 -\
    1;03849 -1;04144 -1;04168 -1;04658 -1;04874 -2;05726 -2;05773 -2;06903 -2;07350 -1;07943 -1;07\
    975 -1;08191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00936 P001.0523;03849 P001.0538;04144 P001.0539;04168 P001.0540;04658 P001.0541;04874 P001.054\
    2;05726 P001.0543;05773 P001.0544;06903 P001.0545;04874 P001.0546;05726 P001.0547;05773 P001.0\
    548;06903 P001.0549;07350 P001.0550;07943 P001.0551;07975 P001.0552;08191 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (289275) 33554432, degreeTerms% "00925 1;0093\
    2 -1;03986 -1;04144 -1;04578 -1;04658 -1;05525 -2;05726 -2;06703 -2;06903 -2;07743 -1;0794\
    3 -1;08101 -1;08191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00932 P001.0523;03986 P001.0554;04144 P001.0539;04578 P001.0555;04658 P001.0541;05525 P001.055\
    6;05726 P001.0543;06703 P001.0557;06903 P001.0545;05525 P001.0558;05726 P001.0547;06703 P001.0\
    559;06903 P001.0549;07743 P001.0560;07943 P001.0551;08101 P001.0561;08191 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1528445) 67108864, degreeTerms% "00925 1;00929 \
    -1;04011 -1;04168 -1;04578 -1;04658 -1;05602 -2;05773 -2;06703 -2;06903 -2;07775 -1;07975 -1;0\
    8101 -1;08191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00929 P001.0523;04011 P001.0562;04168 P001.0540;04578 P001.0555;04658 P001.0541;05602 P001.056\
    3;05773 P001.0544;06703 P001.0557;06903 P001.0545;05602 P001.0564;05773 P001.0548;06703 P001.0\
    559;06903 P001.0549;07775 P001.0565;07975 P001.0552;08101 P001.0561;08191 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1639867) 67108864, degreeTerms% "00925 1;00926 -\
    1;04809 -1;04874 -1;05525 -1;05726 -1;05602 -1;05773 -1;06703 -1;06903 -1;07240 -1;07350 -1;07\
    743 -1;07943 -1;07775 -1;07975 -1;08101 -1;08191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00926 P001.0566;04809 P001.0567;04874 P001.0542;05525 P001.0556;05726 P001.0543;05602 P001.056\
    3;05773 P001.0544;06703 P001.0557;06903 P001.0545;07240 P001.0568;07350 P001.0550;07743 P001.0\
    560;07943 P001.0551;07775 P001.0565;07975 P001.0552;08101 P001.0561;08191 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00925 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1639867) 67108864, degreeTerms% "00925 1;00926 -\
    1;04809 -1;04874 -1;05525 -1;05726 -1;05602 -1;05773 -1;06703 -1;06903 -1;07240 -1;07350 -1;07\
    743 -1;07943 -1;07775 -1;07975 -1;08101 -1;08191 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00926 P001.0566;04809 P001.0567;04874 P001.0542;05525 P001.0556;05726 P001.0543;05602 P001.056\
    3;05773 P001.0544;06703 P001.0557;06903 P001.0545;07240 P001.0568;07350 P001.0550;07743 P001.0\
    560;07943 P001.0551;07775 P001.0565;07975 P001.0552;08101 P001.0561;08191 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-262167) 67108864, degreeTerms% "00411 1;00418 -\
    1;00952 -1;01631 -2;02368 -1;02431 -1;02939 -2;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00418 P001.0481;00952 P001.0523;01631 P001.0524;01631 P001.0525;02368 P001.0526;02431 P001.057\
    7;02939 P001.0528;02939 P001.0570;03475 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;0041\
    4 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00414 P001.0571;01253 P001.0572;01631 P001.0524;02160 P001.0532;02368 P001.0526;02635 P001.057\
    3;02939 P001.0528;03229 P001.0534;03475 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-84467) 67108864, degreeTerms% "00411 1;0041\
    4 -1;01253 -1;01631 -1;02160 -1;02368 -1;02635 -1;02939 -1;03229 -1;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00414 P001.0571;01253 P001.0572;01631 P001.0524;02160 P001.0532;02368 P001.0526;02635 P001.057\
    3;02939 P001.0528;03229 P001.0534;03475 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00411 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-345069) 33554432, degreeTerms% "00411 1;00412 -\
    1;01839 -1;02431 -1;02635 -2;02939 -2;03229 -1;03475 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00412 P001.0481;01839 P001.0537;02431 P001.0577;02635 P001.0573;02939 P001.0528;02635 P001.053\
    6;02939 P001.0570;03229 P001.0534;03475 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-514655) 8388608, degreeTerms% "00941 1;0095\
    2 -1;03854 -1;04180 -2;04669 -1;04852 -1;05740 -2;06910 -1;04886 -1;05780 -2;06941 -1;0735\
    6 -1;07981 -2;08197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00952 P001.0523;03854 P001.0538;04180 P001.0539;04180 P001.0540;04669 P001.0541;04852 P001.057\
    8;05740 P001.0543;05740 P001.0574;06910 P001.0545;04886 P001.0601;05780 P001.0547;05780 P001.0\
    575;06941 P001.0549;07356 P001.0550;07981 P001.0551;07981 P001.0552;08197 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3345447) 67108864, degreeTerms% "00941 1;00947 \
    -1;04023 -1;04180 -1;04596 -1;04669 -1;05539 -1;05740 -1;06710 -1;06910 -1;05616 -1;05780 -1;0\
    6741 -1;06941 -1;07781 -1;07981 -1;08107 -1;08197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00947 P001.0576;04023 P001.0554;04180 P001.0539;04596 P001.0555;04669 P001.0541;05539 P001.055\
    6;05740 P001.0543;06710 P001.0557;06910 P001.0545;05616 P001.0558;05780 P001.0547;06741 P001.0\
    559;06941 P001.0549;07781 P001.0560;07981 P001.0551;08107 P001.0561;08197 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (3345447) 67108864, degreeTerms% "00941 1;00947 \
    -1;04023 -1;04180 -1;04596 -1;04669 -1;05539 -1;05740 -1;06710 -1;06910 -1;05616 -1;05780 -1;0\
    6741 -1;06941 -1;07781 -1;07981 -1;08107 -1;08197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00947 P001.0576;04023 P001.0554;04180 P001.0539;04596 P001.0555;04669 P001.0541;05539 P001.055\
    6;05740 P001.0543;06710 P001.0557;06910 P001.0545;05616 P001.0558;05780 P001.0547;06741 P001.0\
    559;06941 P001.0549;07781 P001.0560;07981 P001.0551;08107 P001.0561;08197 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1747789) 33554432, degreeTerms% "00941 1;0\
    0944 -1;04751 -1;04852 -1;05539 -2;05740 -2;06710 -1;06910 -1;07246 -1;07356 -1;07781 -2;0\
    7981 -2;08107 -1;08197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00944 P001.0523;04751 P001.0567;04852 P001.0578;05539 P001.0556;05740 P001.0543;05539 P001.056\
    3;05740 P001.0574;06710 P001.0557;06910 P001.0545;07246 P001.0568;07356 P001.0550;07781 P001.0\
    560;07981 P001.0551;07781 P001.0565;07981 P001.0552;08107 P001.0561;08197 P001.0553"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00941 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3798951) 33554432, degreeTerms% "00941 1;0\
    0942 -1;04816 -1;04886 -1;05616 -2;05780 -2;06741 -1;06941 -1;07246 -1;07356 -1;07781 -2;0\
    7981 -2;08107 -1;08197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00942 P001.0523;04816 P001.0579;04886 P001.0601;05616 P001.0558;05780 P001.0547;05616 P001.056\
    4;05780 P001.0575;06741 P001.0559;06941 P001.0549;07246 P001.0568;07356 P001.0550;07781 P001.0\
    560;07981 P001.0551;07781 P001.0565;07981 P001.0552;08107 P001.0561;08197 P001.0553"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (147313) 8388608, degreeTerms% "00957 1;0096\
    5 -1;03859 -1;04186 -2;04674 -1;04868 -2;05752 -4;06916 -2;07362 -1;07988 -2;08203 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00965 P001.0523;03859 P001.0538;04186 P001.0539;04186 P001.0540;04674 P001.0541;04868 P001.057\
    8;05752 P001.0543;05752 P001.0574;06916 P001.0545;04868 P001.0601;05752 P001.0547;05752 P001.0\
    575;06916 P001.0549;07362 P001.0550;07988 P001.0551;07988 P001.0552;08203 P001.0553"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4058111) 67108864, degreeTerms% "00957 1;0\
    0961 -1;04030 -1;04186 -1;04602 -1;04674 -1;05553 -2;05752 -2;06716 -2;06916 -2;07788 -1;0\
    7988 -1;08113 -1;08203 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00961 P001.0576;04030 P001.0554;04186 P001.0539;04602 P001.0555;04674 P001.0541;05553 P001.055\
    6;05752 P001.0543;06716 P001.0557;06916 P001.0545;05553 P001.0558;05752 P001.0547;06716 P001.0\
    559;06916 P001.0549;07788 P001.0560;07988 P001.0551;08113 P001.0561;08203 P001.0553"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00336




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-4058111) 67108864, degreeTerms% "00957 1;00961 \
    -1;04030 -1;04186 -1;04602 -1;04674 -1;05553 -2;05752 -2;06716 -2;06916 -2;07788 -1;07988 -1;0\
    8113 -1;08203 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00961 P001.0576;04030 P001.0554;04186 P001.0539;04602 P001.0555;04674 P001.0541;05553 P001.055\
    6;05752 P001.0543;06716 P001.0557;06916 P001.0545;05553 P001.0558;05752 P001.0547;06716 P001.0\
    559;06916 P001.0549;07788 P001.0560;07988 P001.0551;08113 P001.0561;08203 P001.0553"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-553343) 67108864, degreeTerms% "00957 1;00958 -\
    1;04764 -1;04868 -1;05553 -2;05752 -2;06716 -1;06916 -1;07252 -1;07362 -1;07788 -2;07988 -2;08\
    113 -1;08203 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00958 P001.0566;04764 P001.0567;04868 P001.0578;05553 P001.0556;05752 P001.0543;05553 P001.056\
    3;05752 P001.0574;06716 P001.0557;06916 P001.0545;07252 P001.0568;07362 P001.0550;07788 P001.0\
    560;07988 P001.0551;07788 P001.0565;07988 P001.0552;08113 P001.0561;08203 P001.0553"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00957 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-553343) 67108864, degreeTerms% "00957 1;00958 -\
    1;04764 -1;04868 -1;05553 -2;05752 -2;06716 -1;06916 -1;07252 -1;07362 -1;07788 -2;07988 -2;08\
    113 -1;08203 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00958 P001.0566;04764 P001.0567;04868 P001.0578;05553 P001.0556;05752 P001.0543;05553 P001.056\
    3;05752 P001.0574;06716 P001.0557;06916 P001.0545;07252 P001.0568;07362 P001.0550;07788 P001.0\
    560;07988 P001.0551;07788 P001.0565;07988 P001.0552;08113 P001.0561;08203 P001.0553"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1574029) 16777216, degreeTerms% "00435 1;00442 \
    -1;00980 -1;01651 -2;02383 -1;02488 -1;02994 -2;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00442 P001.0481;00980 P001.0523;01651 P001.0524;01651 P001.0525;02383 P001.0526;02488 P001.057\
    7;02994 P001.0528;02994 P001.0570;03503 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (329721) 67108864, degreeTerms% "00435 1;0043\
    8 -1;01227 -1;01651 -1;02176 -1;02383 -1;02690 -1;02994 -1;03257 -1;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00438 P001.0571;01227 P001.0531;01651 P001.0524;02176 P001.0532;02383 P001.0526;02690 P001.057\
    3;02994 P001.0528;03257 P001.0534;03503 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (329721) 67108864, degreeTerms% "00435 1;0043\
    8 -1;01227 -1;01651 -1;02176 -1;02383 -1;02690 -1;02994 -1;03257 -1;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00438 P001.0571;01227 P001.0531;01651 P001.0524;02176 P001.0532;02383 P001.0526;02690 P001.057\
    3;02994 P001.0528;03257 P001.0534;03503 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00435 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-7386271) 16777216, degreeTerms% "00435 1;00436 \
    -1;01892 -1;02488 -1;02690 -2;02994 -2;03257 -1;03503 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00436 P001.0481;01892 P001.0537;02488 P001.0577;02690 P001.0573;02994 P001.0528;02690 P001.053\
    6;02994 P001.0570;03257 P001.0534;03503 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-179771) 33554432, degreeTerms% "00969 1;00980 -\
    1;03864 -1;04191 -2;04678 -1;04880 -1;05766 -2;06935 -1;04890 -1;05790 -2;06960 -1;07379 -1;08\
    015 -2;08217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00980 P001.0523;03864 P001.0538;04191 P001.0539;04191 P001.0540;04678 P001.0541;04880 P001.057\
    8;05766 P001.0543;05766 P001.0574;06935 P001.0545;04890 P001.0546;05790 P001.0547;05790 P001.0\
    575;06960 P001.0549;07379 P001.0550;08015 P001.0551;08015 P001.0552;08217 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (25017) 16777216, degreeTerms% "00969 1;00975 -1;\
    04036 -1;04191 -1;04607 -1;04678 -1;05567 -1;05766 -1;06735 -1;06935 -1;05630 -1;05790 -1;0676\
    0 -1;06960 -1;07815 -1;08015 -1;08127 -1;08217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00975 P001.0576;04036 P001.0554;04191 P001.0539;04607 P001.0555;04678 P001.0541;05567 P001.055\
    6;05766 P001.0543;06735 P001.0557;06935 P001.0545;05630 P001.0558;05790 P001.0547;06760 P001.0\
    559;06960 P001.0549;07815 P001.0560;08015 P001.0551;08127 P001.0561;08217 P001.0553"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (25017) 16777216, degreeTerms% "00969 1;00975 -1;\
    04036 -1;04191 -1;04607 -1;04678 -1;05567 -1;05766 -1;06735 -1;06935 -1;05630 -1;05790 -1;0676\
    0 -1;06960 -1;07815 -1;08015 -1;08127 -1;08217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00975 P001.0576;04036 P001.0554;04191 P001.0539;04607 P001.0555;04678 P001.0541;05567 P001.055\
    6;05766 P001.0543;06735 P001.0557;06935 P001.0545;05630 P001.0558;05790 P001.0547;06760 P001.0\
    559;06960 P001.0549;07815 P001.0560;08015 P001.0551;08127 P001.0561;08217 P001.0553"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (6109991) 67108864, degreeTerms% "00969 1;00972 \
    -1;04776 -1;04880 -1;05567 -2;05766 -2;06735 -1;06935 -1;07269 -1;07379 -1;07815 -2;08015 -2;0\
    8127 -1;08217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00972 P001.0523;04776 P001.0567;04880 P001.0578;05567 P001.0556;05766 P001.0543;05567 P001.056\
    3;05766 P001.0574;06735 P001.0557;06935 P001.0545;07269 P001.0568;07379 P001.0550;07815 P001.0\
    560;08015 P001.0551;07815 P001.0565;08015 P001.0552;08127 P001.0561;08217 P001.0553"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00969 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-331763) 16777216, degreeTerms% "00969 1;00970 \
    -1;04828 -1;04890 -1;05630 -2;05790 -2;06760 -1;06960 -1;07269 -1;07379 -1;07815 -2;08015 -2;0\
    8127 -1;08217 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00970 P001.0523;04828 P001.0579;04890 P001.0546;05630 P001.0558;05790 P001.0547;05630 P001.056\
    4;05790 P001.0575;06760 P001.0559;06960 P001.0549;07269 P001.0568;07379 P001.0550;07815 P001.0\
    560;08015 P001.0551;07815 P001.0565;08015 P001.0552;08127 P001.0561;08217 P001.0553"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1834305) 33554432, degreeTerms% "00071 1;0007\
    2 -1;00466 -1;00591 -2;00679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00072 P001.0443;00466 P001.0483;00591 P001.0482;00591 P001.0479;00679 P001.0602"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-408923) 33554432, degreeTerms% "00071 1;00076 \
    -1;00276 -1;00591 -1;00526 -1;00679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0603;00276 P001.0481;00526 P001.0604;00591 P001.0482;00679 P001.0602"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00071 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-408923) 33554432, degreeTerms% "00071 1;00076 \
    -1;00276 -1;00591 -1;00526 -1;00679 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0603;00276 P001.0481;00526 P001.0604;00591 P001.0482;00679 P001.0602"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-439271) 16777216, degreeTerms% "00459 1;00466 \
    -1;00993 -1;01672 -2;02399 -1;02501 -1;03070 -2;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00466 P001.0481;00993 P001.0523;01672 P001.0524;01672 P001.0525;02399 P001.0526;02501 P001.052\
    7;03070 P001.0528;03070 P001.0570;03515 P001.0605"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00352




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (512163) 67108864, degreeTerms% "00459 1;0046\
    2 -1;01172 -1;01672 -1;02213 -1;02399 -1;02727 -1;03070 -1;03269 -1;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00462 P001.0571;01172 P001.0531;01672 P001.0524;02213 P001.0532;02399 P001.0526;02727 P001.053\
    3;03070 P001.0528;03269 P001.0606;03515 P001.0605"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (512163) 67108864, degreeTerms% "00459 1;0046\
    2 -1;01172 -1;01672 -1;02213 -1;02399 -1;02727 -1;03070 -1;03269 -1;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00462 P001.0571;01172 P001.0531;01672 P001.0524;02213 P001.0532;02399 P001.0526;02727 P001.053\
    3;03070 P001.0528;03269 P001.0606;03515 P001.0605"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00459 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2347335) 33554432, degreeTerms% "00459 1;00460 \
    -1;02019 -1;02501 -1;02727 -2;03070 -2;03269 -1;03515 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00460 P001.0481;02019 P001.0537;02501 P001.0527;02727 P001.0533;03070 P001.0528;02727 P001.058\
    1;03070 P001.0570;03269 P001.0606;03515 P001.0605"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-707981) 33554432, degreeTerms% "00985 1;00993 -\
    1;03869 -1;04198 -2;04684 -1;04895 -2;05809 -4;07005 -2;07402 -1;08061 -2;08223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00993 P001.0523;03869 P001.0538;04198 P001.0539;04198 P001.0540;04684 P001.0541;04895 P001.054\
    2;05809 P001.0543;05809 P001.0574;07005 P001.0545;04895 P001.0546;05809 P001.0547;05809 P001.0\
    575;07005 P001.0549;07402 P001.0550;08061 P001.0551;08061 P001.0552;08223 P001.0553"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-73657) 33554432, degreeTerms% "00985 1;0098\
    9 -1;04050 -1;04198 -1;04620 -1;04684 -1;05665 -2;05809 -2;06805 -2;07005 -2;07861 -1;0806\
    1 -1;08133 -1;08223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00989 P001.0576;04050 P001.0554;04198 P001.0539;04620 P001.0555;04684 P001.0541;05665 P001.055\
    6;05809 P001.0543;06805 P001.0557;07005 P001.0545;05665 P001.0558;05809 P001.0547;06805 P001.0\
    559;07005 P001.0549;07861 P001.0560;08061 P001.0551;08133 P001.0561;08223 P001.0553"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-73657) 33554432, degreeTerms% "00985 1;0098\
    9 -1;04050 -1;04198 -1;04620 -1;04684 -1;05665 -2;05809 -2;06805 -2;07005 -2;07861 -1;0806\
    1 -1;08133 -1;08223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00989 P001.0576;04050 P001.0554;04198 P001.0539;04620 P001.0555;04684 P001.0541;05665 P001.055\
    6;05809 P001.0543;06805 P001.0557;07005 P001.0545;05665 P001.0558;05809 P001.0547;06805 P001.0\
    559;07005 P001.0549;07861 P001.0560;08061 P001.0551;08133 P001.0561;08223 P001.0553"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (83913) 8388608, degreeTerms% "00985 1;00986 -1;0\
    4846 -1;04895 -1;05665 -2;05809 -2;06805 -1;07005 -1;07292 -1;07402 -1;07861 -2;08061 -2;0813\
    3 -1;08223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00986 P001.0566;04846 P001.0567;04895 P001.0542;05665 P001.0556;05809 P001.0543;05665 P001.056\
    3;05809 P001.0574;06805 P001.0557;07005 P001.0545;07292 P001.0568;07402 P001.0550;07861 P001.0\
    560;08061 P001.0551;07861 P001.0565;08061 P001.0552;08133 P001.0561;08223 P001.0553"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00985 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (83913) 8388608, degreeTerms% "00985 1;00986 -1;0\
    4846 -1;04895 -1;05665 -2;05809 -2;06805 -1;07005 -1;07292 -1;07402 -1;07861 -2;08061 -2;0813\
    3 -1;08223 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00986 P001.0566;04846 P001.0567;04895 P001.0542;05665 P001.0556;05809 P001.0543;05665 P001.056\
    3;05809 P001.0574;06805 P001.0557;07005 P001.0545;07292 P001.0568;07402 P001.0550;07861 P001.0\
    560;08061 P001.0551;07861 P001.0565;08061 P001.0552;08133 P001.0561;08223 P001.0553"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 \
    -1;00031 -1;00084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00007 P001.0441;00031 P001.0442;00084 P001.0443"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00006 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7124639) 67108864, degreeTerms% "00006 1;00007 \
    -1;00031 -1;00084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00007 P001.0441;00031 P001.0442;00084 P001.0443"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1258231) 16777216, degreeTerms% "00018 1;00022 \
    -1;00168 -1;00475 -1;00280 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00022 P001.0442;00168 P001.0444;00280 P001.0445;00475 P001.0446;00580 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-670729) 33554432, degreeTerms% "00018 1;00019 \
    -1;00226 -1;00475 -1;00403 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00019 P001.0442;00226 P001.0450;00403 P001.0472;00475 P001.0446;00580 P001.0447"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00018 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4098063) 33554432, degreeTerms% "00018 1;0003\
    2 -1;00120 -1;00280 -1;00403 -1;00580 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00032 P001.0442;00120 P001.0471;00280 P001.0445;00403 P001.0472;00580 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4869337) 33554432, degreeTerms% "00216 1;0021\
    7 -1;01012 -1;01419 -1;01960 -1;02242 -1;02516 -1;02775 -1;02718 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00217 P001.0464;01012 P001.0474;01960 P001.0456;01419 P001.0466;02242 P001.0457;02516 P001.046\
    7;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-35305) 33554432, degreeTerms% "00216 1;00226 -\
    1;00864 -1;01419 -1;01239 -1;02242 -1;01902 -1;02775 -1;02150 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00226 P001.0464;00864 P001.0465;01239 P001.0453;01902 P001.0461;02150 P001.0455;01419 P001.046\
    6;02242 P001.0457;02775 P001.0517;03056 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-215893) 67108864, degreeTerms% "00216 1;00236 \
    -1;00805 -1;01960 -1;01239 -1;02242 -1;01373 -1;02718 -1;02150 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00236 P001.0464;00805 P001.0452;01239 P001.0453;01373 P001.0454;02150 P001.0455;01960 P001.045\
    6;02242 P001.0457;02718 P001.0458;03056 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00368




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00216 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2340943) 67108864, degreeTerms% "00216 1;00220 \
    -1;01074 -1;02516 -1;01902 -1;02775 -1;01373 -1;02718 -1;02150 -1;03056 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00220 P001.0464;01074 P001.0460;01373 P001.0454;01902 P001.0461;02150 P001.0455;02516 P001.046\
    7;02718 P001.0458;02775 P001.0517;03056 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1650895) 16777216, degreeTerms% "00017 1;00031 \
    -1;00119 -1;00279 -1;00399 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00031 P001.0442;00119 P001.0448;00279 P001.0445;00399 P001.0449;00579 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1477135) 67108864, degreeTerms% "00017 1;00021 \
    -1;00167 -1;00279 -1;00474 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00021 P001.0442;00167 P001.0444;00279 P001.0445;00474 P001.0446;00579 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00017 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2215083) 33554432, degreeTerms% "00017 1;00018 \
    -1;00216 -1;00399 -1;00474 -1;00579 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00018 P001.0442;00216 P001.0450;00399 P001.0449;00474 P001.0446;00579 P001.0447"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-64847) 33554432, degreeTerms% "00162 1;0016\
    8 -1;00753 -1;01282 -1;01108 -1;02031 -1;01833 -1;02626 -1;02029 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00168 P001.0464;00753 P001.0465;01108 P001.0453;01833 P001.0461;02029 P001.0455;01282 P001.046\
    6;02031 P001.0457;02626 P001.0463;03022 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4350741) 67108864, degreeTerms% "00162 1;00163 \
    -1;01007 -1;01282 -1;01835 -1;02031 -1;02514 -1;02626 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00163 P001.0464;01007 P001.0468;01835 P001.0607;01282 P001.0466;02031 P001.0457;02514 P001.046\
    2;02621 P001.0458;02626 P001.0463;03022 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (157275) 33554432, degreeTerms% "00162 1;0017\
    0 -1;00750 -1;01108 -1;01835 -1;02031 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00170 P001.0451;00750 P001.0484;01108 P001.0453;01273 P001.0454;02029 P001.0455;01835 P001.060\
    7;02031 P001.0457;02621 P001.0458;03022 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00162 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-6311) 33554432, degreeTerms% "00162 1;00165 -1;\
    00998 -1;01833 -1;02514 -1;02626 -1;01273 -1;02029 -1;02621 -1;03022 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00165 P001.0451;00998 P001.0460;01273 P001.0454;01833 P001.0461;02029 P001.0455;02514 P001.046\
    2;02621 P001.0458;02626 P001.0463;03022 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (139015) 67108864, degreeTerms% "00997 1;0101\
    2 -1;03897 -1;04209 -1;05066 -1;05821 -1;05409 -1;06256 -1;08227 -1;08712 -1;06051 -1;0638\
    2 -1;08616 -1;08887 -1;09534 -1;09706 -1;09981 -1;10178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01012 P001.0608;03897 P001.0609;04209 P001.0610;05066 P001.0611;05821 P001.0612;05409 P001.061\
    3;06256 P001.0614;08227 P001.0615;08712 P001.0616;06051 P001.0617;06382 P001.0618;08616 P001.0\
    619;08887 P001.0620;09534 P001.0621;09706 P001.0622;09981 P001.0623;10178 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-6095727) 33554432, degreeTerms% "00997 1;01007 \
    -1;03949 -1;04209 -1;05171 -1;05821 -1;05968 -1;06256 -1;08538 -1;08712 -1;05478 -1;06382 -1;0\
    8313 -1;08887 -1;09600 -1;09706 -1;10030 -1;10178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01007 P001.0608;03949 P001.0625;04209 P001.0610;05171 P001.0626;05821 P001.0612;05968 P001.062\
    7;06256 P001.0614;08538 P001.0628;08712 P001.0616;05478 P001.0629;06382 P001.0618;08313 P001.0\
    630;08887 P001.0620;09600 P001.0631;09706 P001.0622;10030 P001.0632;10178 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-35123) 2097152, degreeTerms% "00997 1;0100\
    3 -1;04694 -1;05066 -1;05171 -1;05821 -1;07011 -1;08227 -1;08538 -1;08712 -1;07037 -1;0861\
    6 -1;08313 -1;08887 -1;09758 -1;09981 -1;10030 -1;10178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01003 P001.0608;04694 P001.0633;05066 P001.0611;05171 P001.0626;05821 P001.0612;07011 P001.063\
    4;08227 P001.0615;08538 P001.0628;08712 P001.0616;07037 P001.0635;08616 P001.0619;08313 P001.0\
    630;08887 P001.0620;09758 P001.0636;09981 P001.0623;10030 P001.0632;10178 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9412451) 67108864, degreeTerms% "00997 1;0\
    1000 -1;04936 -1;05409 -1;05968 -1;06256 -1;07011 -1;08227 -1;08538 -1;08712 -1;09492 -1;0\
    9534 -1;09600 -1;09706 -1;09758 -1;09981 -1;10030 -1;10178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01000 P001.0608;04936 P001.0637;05409 P001.0613;05968 P001.0627;06256 P001.0614;07011 P001.063\
    4;08227 P001.0615;08538 P001.0628;08712 P001.0616;09492 P001.0638;09534 P001.0621;09600 P001.0\
    631;09706 P001.0622;09758 P001.0636;09981 P001.0623;10030 P001.0632;10178 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00997 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-82249) 1048576, degreeTerms% "00997 1;0099\
    8 -1;04986 -1;06051 -1;05478 -1;06382 -1;07037 -1;08616 -1;08313 -1;08887 -1;09492 -1;0953\
    4 -1;09600 -1;09706 -1;09758 -1;09981 -1;10030 -1;10178 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00998 P001.0608;04986 P001.0639;06051 P001.0617;05478 P001.0629;06382 P001.0618;07037 P001.063\
    5;08616 P001.0619;08313 P001.0630;08887 P001.0620;09492 P001.0638;09534 P001.0621;09600 P001.0\
    631;09706 P001.0622;09758 P001.0636;09981 P001.0623;10030 P001.0632;10178 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-13642501) 67108864, degreeTerms% "00048 1;0005\
    7 -1;00141 -1;00338 -1;00329 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00057 P001.0442;00141 P001.0448;00329 P001.0445;00338 P001.0449;00611 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-7297) 262144, degreeTerms% "00048 1;00049 -1;0\
    0190 -1;00338 -1;00490 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00049 P001.0442;00190 P001.0450;00338 P001.0449;00490 P001.0446;00611 P001.0447"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00048 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (205) 32768, degreeTerms% "00048 1;00052 -1;0018\
    1 -1;00329 -1;00490 -1;00611 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00052 P001.0442;00181 P001.0444;00329 P001.0445;00490 P001.0446;00611 P001.0447"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00368
end
end
end

/- ENReplay.Batches.Degree.B0006 -/
section
/- ENReplay.Batches.Degree.B0006 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows00384




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7234239) 67108864, degreeTerms% "00184 1;00203 \
    -1;00771 -1;01319 -1;01144 -1;02068 -1;01865 -1;02647 -1;02108 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00203 P001.0464;00771 P001.0452;01144 P001.0453;01319 P001.0454;02068 P001.0455;01865 P001.045\
    6;02108 P001.0457;02647 P001.0458;03037 P001.0459"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (3708461) 67108864, degreeTerms% "00184 1;00187 -\
    1;01028 -1;01319 -1;01851 -1;02068 -1;02530 -1;02647 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00187 P001.0464;01028 P001.0460;01319 P001.0454;01851 P002.0640;02068 P001.0455;02530 P001.046\
    2;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2493877) 67108864, degreeTerms% "00184 1;00193 -\
    1;00787 -1;01144 -1;01851 -1;02068 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00193 P001.0464;00787 P002.0641;01144 P001.0453;01851 P002.0640;02068 P001.0455;01331 P001.046\
    6;02108 P001.0457;02697 P001.0463;03037 P001.0459"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00184 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1873851) 33554432, degreeTerms% "00184 1;00185 -\
    1;01040 -1;01865 -1;02530 -1;02647 -1;01331 -1;02108 -1;02697 -1;03037 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00185 P001.0464;01040 P001.0468;01865 P001.0456;01331 P001.0466;02108 P001.0457;02530 P001.046\
    2;02647 P001.0458;02697 P001.0463;03037 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (4857511) 67108864, degreeTerms% "01018 1;01033 -\
    1;03903 -1;04222 -1;05080 -1;05834 -1;05421 -1;06263 -1;08239 -1;08719 -1;06037 -1;06368 -1;08\
    623 -1;08894 -1;09541 -1;09713 -1;09988 -1;10185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01033 P001.0608;03903 P001.0609;04222 P001.0610;05080 P001.0611;05834 P001.0612;05421 P001.061\
    3;06263 P001.0614;08239 P001.0615;08719 P001.0616;06037 P001.0617;06368 P001.0618;08623 P001.0\
    619;08894 P001.0620;09541 P001.0621;09713 P001.0622;09988 P001.0623;10185 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (3759019) 67108864, degreeTerms% "01018 1;01028 -\
    1;03955 -1;04222 -1;05178 -1;05834 -1;05974 -1;06263 -1;08544 -1;08719 -1;05471 -1;06368 -1;08\
    325 -1;08894 -1;09607 -1;09713 -1;10037 -1;10185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01028 P001.0608;03955 P001.0625;04222 P001.0610;05178 P001.0626;05834 P001.0612;05974 P001.062\
    7;06263 P001.0614;08544 P001.0628;08719 P001.0616;05471 P001.0629;06368 P001.0618;08325 P001.0\
    630;08894 P001.0620;09607 P002.0642;09713 P001.0622;10037 P001.0632;10185 P001.0624"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-693005) 67108864, degreeTerms% "01018 1;01024 -\
    1;04713 -1;05080 -1;05178 -1;05834 -1;07031 -1;08239 -1;08544 -1;08719 -1;07050 -1;08623 -1;08\
    325 -1;08894 -1;09785 -1;09988 -1;10037 -1;10185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01024 P001.0608;04713 P001.0633;05080 P001.0611;05178 P001.0626;05834 P001.0612;07031 P001.063\
    4;08239 P001.0615;08544 P001.0628;08719 P001.0616;07050 P001.0635;08623 P001.0619;08325 P001.0\
    630;08894 P001.0620;09785 P001.0636;09988 P001.0623;10037 P001.0632;10185 P001.0624"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (26664257) 67108864, degreeTerms% "01018 1;01021 \
    -1;04943 -1;05421 -1;05974 -1;06263 -1;07031 -1;08239 -1;08544 -1;08719 -1;09496 -1;09541 -1;0\
    9607 -1;09713 -1;09785 -1;09988 -1;10037 -1;10185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01021 P001.0608;04943 P001.0637;05421 P001.0613;05974 P001.0627;06263 P001.0614;07031 P001.063\
    4;08239 P001.0615;08544 P001.0628;08719 P001.0616;09496 P002.0643;09541 P001.0621;09607 P002.0\
    642;09713 P001.0622;09785 P001.0636;09988 P001.0623;10037 P001.0632;10185 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01018 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (639645) 33554432, degreeTerms% "01018 1;0101\
    9 -1;04961 -1;06037 -1;05471 -1;06368 -1;07050 -1;08623 -1;08325 -1;08894 -1;09496 -1;0954\
    1 -1;09607 -1;09713 -1;09785 -1;09988 -1;10037 -1;10185 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01019 P001.0608;04961 P002.0644;06037 P001.0617;05471 P001.0629;06368 P001.0618;07050 P001.063\
    5;08623 P001.0619;08325 P001.0630;08894 P001.0620;09496 P002.0643;09541 P001.0621;09607 P002.0\
    642;09713 P001.0622;09785 P001.0636;09988 P001.0623;10037 P001.0632;10185 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 -\
    1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00053 P001.0599;00191 P001.0444;00339 P001.0445;00493 P001.0446;00614 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (3199839) 33554432, degreeTerms% "00052 1;00053 \
    -1;00191 -1;00493 -1;00339 -1;00614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00053 P001.0599;00191 P001.0444;00339 P001.0445;00493 P001.0446;00614 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00052 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-9664979) 33554432, degreeTerms% "00052 1;0006\
    0 -1;00147 -1;00339 -2;00614 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00060 P001.0442;00147 P001.0448;00339 P001.0445;00339 P001.0449;00614 P001.0447"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-846751) 67108864, degreeTerms% "00181 1;00182 \
    -1;01046 -1;01340 -1;01870 -1;02110 -1;02527 -1;02702 -1;02642 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00182 P001.0464;01046 P001.0468;01870 P001.0456;01340 P001.0466;02110 P001.0457;02527 P001.046\
    2;02642 P001.0458;02702 P001.0463;03035 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-88911) 4194304, degreeTerms% "00181 1;0019\
    1 -1;00790 -1;01340 -1;01142 -1;02110 -1;01849 -1;02702 -1;02066 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00191 P001.0464;00790 P001.0465;01142 P001.0453;01849 P001.0461;02066 P001.0455;01340 P001.046\
    6;02110 P001.0457;02702 P001.0463;03035 P001.0459"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2153603) 16777216, degreeTerms% "00181 1;00201 \
    -1;00768 -1;01870 -1;01142 -1;02110 -1;01310 -1;02642 -1;02066 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00201 P001.0464;00768 P001.0452;01142 P001.0453;01310 P001.0454;02066 P001.0455;01870 P001.045\
    6;02110 P001.0457;02642 P001.0458;03035 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00181 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2239817) 33554432, degreeTerms% "00181 1;00185 \
    -1;01019 -1;02527 -1;01849 -1;02702 -1;01310 -1;02642 -1;02066 -1;03035 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00185 P001.0464;01019 P001.0460;01310 P001.0454;01849 P001.0461;02066 P001.0455;02527 P001.046\
    2;02642 P001.0458;02702 P001.0463;03035 P001.0459"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00400




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1896795) 67108864, degreeTerms% "01039 1;01046 -\
    1;03910 -1;04229 -1;05087 -1;05841 -1;05442 -1;06284 -2;08253 -1;08747 -2;05987 -1;08556 -1;09\
    567 -1;09720 -1;09995 -1;10192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01046 P002.0645;03910 P001.0609;04229 P001.0610;05087 P001.0611;05841 P001.0612;05442 P001.061\
    3;06284 P001.0614;08253 P001.0615;08747 P001.0616;05987 P001.0617;06284 P001.0618;08556 P001.0\
    619;08747 P001.0620;09567 P001.0621;09720 P001.0622;09995 P001.0623;10192 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1896795) 67108864, degreeTerms% "01039 1;01046 -\
    1;03910 -1;04229 -1;05087 -1;05841 -1;05987 -1;06284 -2;08556 -1;08747 -2;05442 -1;08253 -1;09\
    567 -1;09720 -1;09995 -1;10192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01046 P002.0645;03910 P001.0609;04229 P001.0610;05087 P001.0611;05841 P001.0612;05442 P001.061\
    3;06284 P001.0614;08253 P001.0615;08747 P001.0616;05987 P001.0617;06284 P001.0618;08556 P001.0\
    619;08747 P001.0620;09567 P001.0621;09720 P001.0622;09995 P001.0623;10192 P001.0624"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-251973) 2097152, degreeTerms% "01039 1;0104\
    3 -1;04701 -1;05087 -2;05841 -1;07017 -2;08253 -2;08556 -2;08747 -2;09765 -1;09995 -2;1019\
    2 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01043 P002.0645;04701 P001.0633;05087 P001.0611;05087 P001.0626;05841 P001.0612;07017 P001.063\
    4;08253 P001.0615;08556 P001.0628;08747 P001.0616;07017 P001.0635;08556 P001.0619;08253 P001.0\
    630;08747 P001.0620;09765 P001.0636;09995 P001.0623;09995 P001.0632;10192 P001.0624"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1976301) 67108864, degreeTerms% "01039 1;01040 \
    -1;04961 -1;05442 -1;05987 -1;06284 -1;07017 -1;08253 -1;08556 -1;08747 -1;09496 -1;09567 -2;0\
    9720 -1;09765 -1;09995 -2;10192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01040 P002.0645;04961 P001.0637;05442 P001.0613;05987 P001.0627;06284 P001.0614;07017 P001.063\
    4;08253 P001.0615;08556 P001.0628;08747 P001.0616;09496 P001.0638;09567 P001.0621;09567 P002.0\
    642;09720 P001.0622;09765 P001.0636;09995 P001.0623;09995 P001.0632;10192 P001.0624"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01039 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1976301) 67108864, degreeTerms% "01039 1;01040 \
    -1;04961 -1;05987 -1;05442 -1;06284 -1;07017 -1;08556 -1;08253 -1;08747 -1;09496 -1;09567 -2;0\
    9720 -1;09765 -1;09995 -2;10192 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01040 P002.0645;04961 P001.0637;05442 P001.0613;05987 P001.0627;06284 P001.0614;07017 P001.063\
    4;08253 P001.0615;08556 P001.0628;08747 P001.0616;09496 P001.0638;09567 P001.0621;09567 P002.0\
    642;09720 P001.0622;09765 P001.0636;09995 P001.0623;09995 P001.0632;10192 P001.0624"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-44796961) 67108864, degreeTerms% "00251 1;0025\
    2 -1;01067 -1;01398 -1;01923 -1;02184 -1;02546 -1;02757 -1;02752 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00252 P001.0464;01067 P001.0474;01923 P001.0456;01398 P001.0466;02184 P001.0457;02546 P001.047\
    6;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6863863) 67108864, degreeTerms% "00251 1;00257 \
    -1;00845 -1;01398 -1;01260 -1;02184 -1;01918 -1;02757 -1;02182 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00257 P001.0464;00845 P001.0465;01260 P001.0453;01918 P001.0461;02182 P001.0455;01398 P001.046\
    6;02184 P001.0457;02757 P001.0463;03077 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-18139481) 67108864, degreeTerms% "00251 1;0025\
    9 -1;00842 -1;01923 -1;01260 -1;02184 -1;01389 -1;02752 -1;02182 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00259 P001.0451;00842 P001.0452;01260 P001.0453;01389 P001.0454;02182 P001.0455;01923 P001.045\
    6;02184 P001.0457;02752 P001.0458;03077 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00251 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (6749019) 33554432, degreeTerms% "00251 1;00254 -\
    1;01055 -1;02546 -1;01918 -1;02757 -1;01389 -1;02752 -1;02182 -1;03077 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00254 P001.0451;01055 P001.0475;01389 P001.0454;01918 P001.0461;02182 P001.0455;02546 P001.047\
    6;02752 P001.0458;02757 P001.0463;03077 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1379331) 8388608, degreeTerms% "01052 1;0106\
    7 -1;03916 -1;04238 -1;05094 -1;05850 -1;05428 -1;06277 -1;08267 -1;08754 -1;06012 -1;0631\
    9 -1;08582 -1;08789 -1;09560 -1;09725 -1;10002 -1;10197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01067 P001.0608;03916 P001.0609;04238 P001.0610;05094 P001.0611;05850 P001.0612;05428 P001.061\
    3;06277 P001.0614;08267 P001.0615;08754 P001.0616;06012 P001.0617;06319 P001.0618;08582 P001.0\
    619;08789 P001.0620;09560 P001.0621;09725 P001.0622;10002 P001.0623;10197 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2593521) 67108864, degreeTerms% "01052 1;0\
    1062 -1;03935 -1;04238 -1;05150 -1;05850 -1;05980 -1;06277 -1;08563 -1;08754 -1;05459 -1;0\
    6319 -1;08284 -1;08789 -1;09593 -1;09725 -1;10016 -1;10197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01062 P001.0608;03935 P001.0625;04238 P001.0610;05150 P001.0626;05850 P001.0612;05980 P001.062\
    7;06277 P001.0614;08563 P001.0628;08754 P001.0616;05459 P001.0629;06319 P001.0618;08284 P001.0\
    630;08789 P001.0620;09593 P002.0642;09725 P001.0622;10016 P001.0632;10197 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3484085) 33554432, degreeTerms% "01052 1;0\
    1058 -1;04720 -1;05094 -1;05150 -1;05850 -1;07024 -1;08267 -1;08563 -1;08754 -1;07064 -1;0\
    8582 -1;08284 -1;08789 -1;09774 -1;10002 -1;10016 -1;10197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01058 P001.0608;04720 P001.0633;05094 P001.0611;05150 P001.0626;05850 P001.0612;07024 P001.063\
    4;08267 P001.0615;08563 P001.0628;08754 P001.0616;07064 P001.0635;08582 P001.0619;08284 P001.0\
    630;08789 P001.0620;09774 P001.0636;10002 P001.0623;10016 P001.0632;10197 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-10635567) 67108864, degreeTerms% "01052 1;\
    01055 -1;04950 -1;05428 -1;05980 -1;06277 -1;07024 -1;08267 -1;08563 -1;08754 -1;09504 -1;\
    09560 -1;09593 -1;09725 -1;09774 -1;10002 -1;10016 -1;10197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01055 P001.0608;04950 P001.0637;05428 P001.0613;05980 P001.0627;06277 P001.0614;07024 P001.063\
    4;08267 P001.0615;08563 P001.0628;08754 P001.0616;09504 P001.0638;09560 P001.0621;09593 P002.0\
    642;09725 P001.0622;09774 P001.0636;10002 P001.0623;10016 P001.0632;10197 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01052 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (20998053) 67108864, degreeTerms% "01052 1;0\
    1053 -1;04979 -1;06012 -1;05459 -1;06319 -1;07064 -1;08582 -1;08284 -1;08789 -1;09504 -1;0\
    9560 -1;09593 -1;09725 -1;09774 -1;10002 -1;10016 -1;10197 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01053 P001.0608;04979 P001.0639;06012 P001.0617;05459 P001.0629;06319 P001.0618;07064 P001.063\
    5;08582 P001.0619;08284 P001.0630;08789 P001.0620;09504 P001.0638;09560 P001.0621;09593 P002.0\
    642;09725 P001.0622;09774 P001.0636;10002 P001.0623;10016 P001.0632;10197 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-12503719) 67108864, degreeTerms% "00001 1;0000\
    2 -1;00027 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00002 P001.0469;00027 P001.0470;00074 P001.0443"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00001 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1160419) 8388608, degreeTerms% "00001 1;00006 \
    -1;00017 -1;00074 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00006 P001.0469;00017 P001.0442;00074 P001.0443"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00416




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-144333) 16777216, degreeTerms% "00013 1;00028 -\
    1;00114 -1;00402 -1;00270 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00028 P001.0442;00114 P001.0471;00270 P001.0445;00402 P001.0472;00576 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-14699699) 67108864, degreeTerms% "00013 1;0001\
    4 -1;00225 -1;00402 -1;00471 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00014 P001.0442;00225 P001.0450;00402 P001.0472;00471 P001.0446;00576 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00013 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1608243) 67108864, degreeTerms% "00013 1;00018 -\
    1;00162 -1;00270 -1;00471 -1;00576 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00018 P001.0442;00162 P001.0444;00270 P001.0445;00471 P001.0446;00576 P001.0447"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (854729) 67108864, degreeTerms% "00219 1;0023\
    8 -1;00808 -1;01379 -1;01241 -1;02152 -1;01955 -1;02723 -1;02240 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00238 P001.0464;00808 P001.0452;01241 P001.0453;01379 P001.0454;02152 P001.0455;01955 P001.045\
    6;02240 P001.0457;02723 P001.0458;03058 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-4953831) 67108864, degreeTerms% "00219 1;00222 \
    -1;01083 -1;01379 -1;01904 -1;02152 -1;02521 -1;02723 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00222 P001.0464;01083 P001.0460;01379 P001.0454;01904 P002.0640;02152 P001.0455;02521 P001.047\
    3;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6913747) 67108864, degreeTerms% "00219 1;00228 \
    -1;00861 -1;01241 -1;01904 -1;02152 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00228 P001.0464;00861 P002.0641;01241 P001.0453;01904 P002.0640;02152 P001.0455;01410 P001.046\
    6;02240 P001.0457;02773 P001.0463;03058 P001.0459"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00219 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (337403) 4194304, degreeTerms% "00219 1;00220 -1;\
    01000 -1;01955 -1;02521 -1;02723 -1;01410 -1;02240 -1;02773 -1;03058 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00220 P001.0464;01000 P001.0474;01955 P001.0456;01410 P001.0466;02240 P001.0457;02521 P001.047\
    3;02723 P001.0458;02773 P001.0463;03058 P001.0459"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1234109) 67108864, degreeTerms% "01073 1;01088 \
    -1;03922 -1;04245 -1;05143 -1;05864 -1;05449 -1;06298 -1;08274 -1;08761 -1;06024 -1;06361 -1;0\
    8643 -1;08901 -1;09574 -1;09732 -1;10009 -1;10204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01088 P001.0608;03922 P001.0609;04245 P001.0610;05143 P001.0611;05864 P001.0612;05449 P002.064\
    6;06298 P001.0614;08274 P001.0615;08761 P001.0616;06024 P001.0617;06361 P001.0618;08643 P001.0\
    619;08901 P001.0620;09574 P001.0621;09732 P001.0622;10009 P001.0623;10204 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (4206601) 67108864, degreeTerms% "01073 1;01083 -\
    1;03961 -1;04245 -1;05192 -1;05864 -1;05999 -1;06298 -1;08570 -1;08761 -1;05466 -1;06361 -1;08\
    332 -1;08901 -1;09600 -1;09732 -1;10044 -1;10204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01083 P001.0608;03961 P001.0625;04245 P001.0610;05192 P001.0626;05864 P001.0612;05999 P001.062\
    7;06298 P001.0614;08570 P001.0628;08761 P001.0616;05466 P001.0629;06361 P001.0618;08332 P001.0\
    630;08901 P001.0620;09600 P002.0642;09732 P001.0622;10044 P001.0632;10204 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1835803) 8388608, degreeTerms% "01073 1;01079 -\
    1;04739 -1;05143 -1;05192 -1;05864 -1;07091 -1;08274 -1;08570 -1;08761 -1;07071 -1;08643 -1;08\
    332 -1;08901 -1;09792 -1;10009 -1;10044 -1;10204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01079 P001.0608;04739 P001.0633;05143 P001.0611;05192 P001.0626;05864 P001.0612;07091 P001.063\
    4;08274 P001.0615;08570 P001.0628;08761 P001.0616;07071 P001.0635;08643 P001.0619;08332 P001.0\
    630;08901 P001.0620;09792 P002.0647;10009 P001.0623;10044 P001.0632;10204 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5458327) 33554432, degreeTerms% "01073 1;0\
    1076 -1;04968 -1;05449 -1;05999 -1;06298 -1;07091 -1;08274 -1;08570 -1;08761 -1;09492 -1;0\
    9574 -1;09600 -1;09732 -1;09792 -1;10009 -1;10044 -1;10204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01076 P001.0608;04968 P001.0637;05449 P002.0646;05999 P001.0627;06298 P001.0614;07091 P001.063\
    4;08274 P001.0615;08570 P001.0628;08761 P001.0616;09492 P002.0648;09574 P001.0621;09600 P002.0\
    642;09732 P001.0622;09792 P002.0647;10009 P001.0623;10044 P001.0632;10204 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01073 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (137461) 4194304, degreeTerms% "01073 1;0107\
    4 -1;04936 -1;06024 -1;05466 -1;06361 -1;07071 -1;08643 -1;08332 -1;08901 -1;09492 -1;0957\
    4 -1;09600 -1;09732 -1;09792 -1;10009 -1;10044 -1;10204 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01074 P001.0608;04936 P002.0644;06024 P001.0617;05466 P001.0629;06361 P001.0618;07071 P001.063\
    5;08643 P001.0619;08332 P001.0630;08901 P001.0620;09492 P002.0648;09574 P001.0621;09600 P002.0\
    642;09732 P001.0622;09792 P002.0647;10009 P001.0623;10044 P001.0632;10204 P001.0624"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (48579493) 67108864, degreeTerms% "01094 1;0\
    1101 -1;03942 -1;04251 -1;05157 -1;05870 -1;05454 -1;06312 -2;08291 -1;08796 -2;06005 -1;0\
    8589 -1;09586 -1;09739 -1;10023 -1;10211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01101 P002.0645;03942 P001.0609;04251 P001.0610;05157 P001.0611;05870 P001.0612;05454 P002.064\
    6;06312 P001.0614;08291 P001.0615;08796 P001.0616;06005 P001.0617;06312 P001.0618;08589 P001.0\
    619;08796 P001.0620;09586 P001.0621;09739 P001.0622;10023 P001.0623;10211 P001.0624"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (48579493) 67108864, degreeTerms% "01094 1;0\
    1101 -1;03942 -1;04251 -1;05157 -1;05870 -1;06005 -1;06312 -2;08589 -1;08796 -2;05454 -1;0\
    8291 -1;09586 -1;09739 -1;10023 -1;10211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01101 P002.0645;03942 P001.0609;04251 P001.0610;05157 P001.0611;05870 P001.0612;05454 P002.064\
    6;06312 P001.0614;08291 P001.0615;08796 P001.0616;06005 P001.0617;06312 P001.0618;08589 P001.0\
    619;08796 P001.0620;09586 P001.0621;09739 P001.0622;10023 P001.0623;10211 P001.0624"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-28040161) 33554432, degreeTerms% "01094 1;0109\
    8 -1;04746 -1;05157 -2;05870 -1;07084 -2;08291 -2;08589 -2;08796 -2;09796 -1;10023 -2;10211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01098 P002.0645;04746 P001.0633;05157 P001.0611;05157 P001.0626;05870 P001.0612;07084 P001.063\
    4;08291 P001.0615;08589 P001.0628;08796 P001.0616;07084 P001.0635;08589 P001.0619;08291 P001.0\
    630;08796 P001.0620;09796 P002.0647;10023 P001.0623;10023 P001.0632;10211 P001.0624"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (63094053) 67108864, degreeTerms% "01094 1;0\
    1095 -1;04954 -1;05454 -1;06005 -1;06312 -1;07084 -1;08291 -1;08589 -1;08796 -1;09501 -1;0\
    9586 -2;09739 -1;09796 -1;10023 -2;10211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01095 P002.0645;04954 P002.0649;05454 P002.0646;06005 P001.0627;06312 P001.0614;07084 P001.063\
    4;08291 P001.0615;08589 P001.0628;08796 P001.0616;09501 P002.0650;09586 P001.0621;09586 P002.0\
    642;09739 P001.0622;09796 P002.0647;10023 P001.0623;10023 P001.0632;10211 P001.0624"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00432




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 4), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01094 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (63094053) 67108864, degreeTerms% "01094 1;01095 \
    -1;04954 -1;06005 -1;05454 -1;06312 -1;07084 -1;08589 -1;08291 -1;08796 -1;09501 -1;09586 -2;0\
    9739 -1;09796 -1;10023 -2;10211 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01095 P002.0645;04954 P002.0649;05454 P002.0646;06005 P001.0627;06312 P001.0614;07084 P001.063\
    4;08291 P001.0615;08589 P001.0628;08796 P001.0616;09501 P002.0650;09586 P001.0621;09586 P002.0\
    642;09739 P001.0622;09796 P002.0647;10023 P001.0623;10023 P001.0632;10211 P001.0624"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;00087 \
    -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00087 P001.0603;00295 P001.0481;00537 P001.0478;00598 P001.0482;00690 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3100753) 67108864, degreeTerms% "00084 1;00087 \
    -1;00295 -1;00537 -1;00598 -1;00690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00087 P001.0603;00295 P001.0481;00537 P001.0478;00598 P001.0482;00690 P001.0480"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00084 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2672775) 33554432, degreeTerms% "00084 1;00085 \
    -1;00456 -1;00598 -2;00690 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00085 P001.0443;00456 P001.0483;00598 P001.0482;00598 P001.0479;00690 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-13933) 16777216, degreeTerms% "00279 1;0028\
    5 -1;01114 -1;01453 -1;02038 -1;02283 -1;02559 -1;02795 -1;03095 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00285 P001.0481;01114 P001.0572;01453 P001.0524;02038 P001.0532;02283 P001.0526;02559 P001.057\
    3;02795 P001.0528;03095 P001.0534;03341 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1771389) 67108864, degreeTerms% "00279 1;00295 \
    -1;00883 -1;01453 -1;01526 -1;02283 -1;02427 -1;02795 -1;02927 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00295 P001.0481;00883 P001.0523;01453 P001.0524;01526 P001.0525;02283 P001.0526;02427 P001.052\
    7;02795 P001.0528;02927 P001.0529;03341 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1055257) 67108864, degreeTerms% "00279 1;00282 -\
    1;01168 -1;02038 -1;01526 -1;02283 -1;02718 -1;03095 -1;02927 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00282 P001.0481;01168 P001.0535;01526 P001.0525;02038 P001.0532;02283 P001.0526;02718 P001.053\
    6;02927 P001.0529;03095 P001.0534;03341 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1761653) 67108864, degreeTerms% "00279 1;00280 -\
    1;01960 -1;02559 -1;02427 -1;02795 -1;02718 -1;03095 -1;02927 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00280 P001.0481;01960 P001.0537;02427 P001.0527;02559 P001.0573;02795 P001.0528;02718 P001.053\
    6;02927 P001.0529;03095 P001.0534;03341 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-287775) 33554432, degreeTerms% "01107 1;01114 -\
    1;03967 -1;04255 -1;05213 -1;05884 -1;05490 -1;06403 -2;08337 -1;08908 -2;06069 -1;08656 -1;09\
    612 -1;10216 -1;10621 -1;10872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01114 P002.0651;03967 P002.0652;04255 P002.0653;05213 P002.0654;05884 P002.0655;05490 P002.065\
    6;06403 P002.0657;08337 P002.0658;08908 P002.0659;06069 P002.0660;06403 P002.0661;08656 P002.0\
    662;08908 P002.0663;09612 P002.0664;10216 P002.0665;10621 P002.0666;10872 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-287775) 33554432, degreeTerms% "01107 1;01114 -\
    1;03967 -1;04255 -1;05213 -1;05884 -1;06069 -1;06403 -2;08656 -1;08908 -2;05490 -1;08337 -1;09\
    612 -1;10216 -1;10621 -1;10872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01114 P002.0651;03967 P002.0652;04255 P002.0653;05213 P002.0654;05884 P002.0655;05490 P002.065\
    6;06403 P002.0657;08337 P002.0658;08908 P002.0659;06069 P002.0660;06403 P002.0661;08656 P002.0\
    662;08908 P002.0663;09612 P002.0664;10216 P002.0665;10621 P002.0666;10872 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (388665) 67108864, degreeTerms% "01107 1;01111 -\
    1;04904 -1;05213 -2;05884 -1;08227 -2;08337 -2;08656 -2;08908 -2;10354 -1;10621 -2;10872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01111 P002.0651;04904 P002.0668;05213 P002.0654;05213 P002.0669;05884 P002.0655;08227 P002.067\
    0;08337 P002.0658;08656 P002.0671;08908 P002.0659;08227 P002.0672;08656 P002.0662;08337 P002.0\
    673;08908 P002.0663;10354 P002.0674;10621 P002.0666;10621 P002.0675;10872 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2645) 8388608, degreeTerms% "01107 1;01108 -1;\
    05066 -1;05490 -1;06069 -1;06403 -1;08227 -1;08337 -1;08656 -1;08908 -1;09508 -1;09612 -2;1021\
    6 -1;10354 -1;10621 -2;10872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01108 P002.0651;05066 P002.0676;05490 P002.0656;06069 P002.0677;06403 P002.0657;08227 P002.067\
    0;08337 P002.0658;08656 P002.0671;08908 P002.0659;09508 P002.0678;09612 P002.0664;09612 P002.0\
    679;10216 P002.0665;10354 P002.0674;10621 P002.0666;10621 P002.0675;10872 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01107 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2645) 8388608, degreeTerms% "01107 1;01108 -1;\
    05066 -1;06069 -1;05490 -1;06403 -1;08227 -1;08656 -1;08337 -1;08908 -1;09508 -1;09612 -2;1021\
    6 -1;10354 -1;10621 -2;10872 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01108 P002.0651;05066 P002.0676;05490 P002.0656;06069 P002.0677;06403 P002.0657;08227 P002.067\
    0;08337 P002.0658;08656 P002.0671;08908 P002.0659;09508 P002.0678;09612 P002.0664;09612 P002.0\
    679;10216 P002.0665;10354 P002.0674;10621 P002.0666;10621 P002.0675;10872 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5580175) 67108864, degreeTerms% "00101 1;0010\
    7 -1;00320 -1;00566 -1;00563 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0443;00320 P001.0481;00563 P001.0478;00566 P001.0482;00709 P001.0480"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1055513) 67108864, degreeTerms% "00101 1;0010\
    2 -1;00389 -1;00566 -1;00647 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00102 P001.0443;00389 P001.0483;00566 P001.0482;00647 P001.0479;00709 P001.0480"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3247937) 33554432, degreeTerms% "00101 1;0010\
    4 -1;00376 -1;00563 -1;00647 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00104 P001.0443;00376 P001.0477;00563 P001.0478;00647 P001.0479;00709 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00432
end
end

/- ENReplay.Batches.Degree.B0007 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows00448




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-410227) 67108864, degreeTerms% "00373 1;00379 -\
    1;01135 -1;01509 -1;02096 -1;02334 -1;02601 -1;02892 -1;03203 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00379 P001.0481;01135 P001.0531;01509 P001.0524;02096 P001.0532;02334 P001.0526;02601 P001.053\
    3;02892 P001.0528;03203 P001.0534;03449 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-792597) 67108864, degreeTerms% "00373 1;00389 -\
    1;00932 -1;01509 -1;01584 -1;02334 -1;02468 -1;02892 -1;03003 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00389 P001.0481;00932 P001.0523;01509 P001.0524;01584 P001.0525;02334 P001.0526;02468 P001.052\
    7;02892 P001.0528;03003 P001.0529;03449 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (586423) 67108864, degreeTerms% "00373 1;0037\
    6 -1;01208 -1;02096 -1;01584 -1;02334 -1;02739 -1;03203 -1;03003 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00376 P001.0481;01208 P001.0535;01584 P001.0525;02096 P001.0532;02334 P001.0526;02739 P001.053\
    6;03003 P001.0529;03203 P001.0534;03449 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-101525) 67108864, degreeTerms% "00373 1;00374 -\
    1;01997 -1;02601 -1;02468 -1;02892 -1;02739 -1;03203 -1;03003 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00374 P001.0481;01997 P001.0537;02468 P001.0527;02601 P001.0533;02892 P001.0528;02739 P001.053\
    6;03003 P001.0529;03203 P001.0534;03449 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (3903511) 33554432, degreeTerms% "00308 1;00320 -\
    1;00896 -1;01472 -1;01468 -1;02298 -1;02450 -1;02850 -1;02841 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00320 P001.0481;00896 P001.0523;01468 P001.0524;01472 P001.0525;02298 P001.0526;02450 P001.052\
    7;02841 P001.0528;02850 P001.0570;03359 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (100311) 2097152, degreeTerms% "00308 1;00311 -1;\
    01130 -1;01472 -1;02055 -1;02298 -1;02596 -1;02850 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00311 P001.0481;01130 P001.0535;01472 P001.0525;02055 P001.0532;02298 P001.0526;02596 P001.053\
    6;02850 P001.0570;03113 P001.0534;03359 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (116369) 33554432, degreeTerms% "00308 1;0031\
    4 -1;01126 -1;01468 -1;02055 -1;02298 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00314 P001.0481;01126 P001.0572;01468 P001.0524;02055 P001.0532;02298 P001.0526;02587 P001.057\
    3;02841 P001.0528;03113 P001.0534;03359 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5368535) 67108864, degreeTerms% "00308 1;00309 \
    -1;01978 -1;02450 -1;02596 -1;02850 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00309 P001.0481;01978 P001.0537;02450 P001.0527;02587 P001.0573;02841 P001.0528;02596 P001.053\
    6;02850 P001.0570;03113 P001.0534;03359 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3340791) 67108864, degreeTerms% "01120 1;01135 \
    -1;03973 -1;04259 -1;05220 -1;05888 -1;05504 -1;06417 -1;08350 -1;08921 -1;06094 -1;06445 -1;0\
    8684 -1;08942 -1;09631 -1;10233 -1;10628 -1;10877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01135 P002.0680;03973 P002.0652;04259 P002.0653;05220 P002.0654;05888 P002.0655;05504 P002.065\
    6;06417 P002.0657;08350 P002.0658;08921 P002.0659;06094 P002.0660;06445 P002.0661;08684 P002.0\
    662;08942 P002.0663;09631 P002.0664;10233 P002.0665;10628 P002.0666;10877 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4364929) 67108864, degreeTerms% "01120 1;01130 \
    -1;03986 -1;04259 -1;05241 -1;05888 -1;06075 -1;06417 -1;08663 -1;08921 -1;05525 -1;06445 -1;0\
    8364 -1;08942 -1;09645 -1;10233 -1;10642 -1;10877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01130 P002.0680;03986 P002.0681;04259 P002.0653;05241 P002.0669;05888 P002.0655;06075 P002.067\
    7;06417 P002.0657;08663 P002.0671;08921 P002.0659;05525 P002.0682;06445 P002.0661;08364 P002.0\
    673;08942 P002.0663;09645 P002.0679;10233 P002.0665;10642 P002.0675;10877 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-360075) 4194304, degreeTerms% "01120 1;01126 -\
    1;04909 -1;05220 -1;05241 -1;05888 -1;08234 -1;08350 -1;08663 -1;08921 -1;08246 -1;08684 -1;08\
    364 -1;08942 -1;10359 -1;10628 -1;10642 -1;10877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01126 P002.0680;04909 P002.0668;05220 P002.0654;05241 P002.0669;05888 P002.0655;08234 P002.067\
    0;08350 P002.0658;08663 P002.0671;08921 P002.0659;08246 P002.0672;08684 P002.0662;08364 P002.0\
    673;08942 P002.0663;10359 P002.0674;10628 P002.0666;10642 P002.0675;10877 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1481135) 67108864, degreeTerms% "01120 1;01123 \
    -1;05073 -1;05504 -1;06075 -1;06417 -1;08234 -1;08350 -1;08663 -1;08921 -1;09520 -1;09631 -1;0\
    9645 -1;10233 -1;10359 -1;10628 -1;10642 -1;10877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01123 P002.0680;05073 P002.0676;05504 P002.0656;06075 P002.0677;06417 P002.0657;08234 P002.067\
    0;08350 P002.0658;08663 P002.0671;08921 P002.0659;09520 P002.0678;09631 P002.0664;09645 P002.0\
    679;10233 P002.0665;10359 P002.0674;10628 P002.0666;10642 P002.0675;10877 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01120 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-28585) 67108864, degreeTerms% "01120 1;01121 -\
    1;05101 -1;06094 -1;05525 -1;06445 -1;08246 -1;08684 -1;08364 -1;08942 -1;09520 -1;09631 -1;09\
    645 -1;10233 -1;10359 -1;10628 -1;10642 -1;10877 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01121 P002.0680;05101 P002.0683;06094 P002.0660;05525 P002.0682;06445 P002.0661;08246 P002.067\
    2;08684 P002.0662;08364 P002.0673;08942 P002.0663;09520 P002.0678;09631 P002.0664;09645 P002.0\
    679;10233 P002.0665;10359 P002.0674;10628 P002.0666;10642 P002.0675;10877 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-562823) 33554432, degreeTerms% "00338 1;00354 \
    -1;00914 -1;01490 -1;01563 -1;02315 -1;02440 -1;02829 -1;02946 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00354 P001.0481;00914 P001.0523;01490 P001.0524;01563 P001.0525;02315 P001.0526;02440 P001.057\
    7;02829 P001.0528;02946 P001.0570;03378 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2256907) 67108864, degreeTerms% "00338 1;0034\
    4 -1;01151 -1;01490 -1;02075 -1;02315 -1;02575 -1;02829 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00344 P001.0481;01151 P001.0572;01490 P001.0524;02075 P001.0532;02315 P001.0526;02575 P001.057\
    3;02829 P001.0528;03132 P001.0534;03378 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2770503) 67108864, degreeTerms% "00338 1;0034\
    1 -1;01189 -1;01563 -1;02075 -1;02315 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00341 P001.0481;01189 P001.0535;01563 P001.0525;02075 P001.0532;02315 P001.0526;02642 P001.053\
    6;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00464




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2189601) 67108864, degreeTerms% "00338 1;00339 -\
    1;01870 -1;02440 -1;02575 -1;02829 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00339 P001.0481;01870 P001.0537;02440 P001.0577;02575 P001.0573;02829 P001.0528;02642 P001.053\
    6;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-178329) 67108864, degreeTerms% "01141 1;01156 -\
    1;03979 -1;04266 -1;05234 -1;05895 -1;05511 -1;06424 -1;08357 -1;08928 -1;06087 -1;06438 -1;08\
    691 -1;08949 -1;09624 -1;10226 -1;10635 -1;10884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01156 P002.0680;03979 P002.0652;04266 P002.0653;05234 P002.0654;05895 P002.0655;05511 P002.065\
    6;06424 P002.0657;08357 P002.0658;08928 P002.0659;06087 P002.0660;06438 P002.0661;08691 P002.0\
    662;08949 P002.0663;09624 P002.0664;10226 P002.0665;10635 P002.0666;10884 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1479089) 67108864, degreeTerms% "01141 1;01151 -\
    1;03992 -1;04266 -1;05248 -1;05895 -1;06081 -1;06424 -1;08670 -1;08928 -1;05518 -1;06438 -1;08\
    371 -1;08949 -1;09638 -1;10226 -1;10649 -1;10884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01151 P002.0680;03992 P002.0681;04266 P002.0653;05248 P002.0669;05895 P002.0655;06081 P002.067\
    7;06424 P002.0657;08670 P002.0671;08928 P002.0659;05518 P002.0682;06438 P002.0661;08371 P002.0\
    673;08949 P002.0663;09638 P002.0679;10226 P002.0665;10649 P002.0675;10884 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2697807) 33554432, degreeTerms% "01141 1;01147 \
    -1;04914 -1;05234 -1;05248 -1;05895 -1;08239 -1;08357 -1;08670 -1;08928 -1;08253 -1;08691 -1;0\
    8371 -1;08949 -1;10366 -1;10635 -1;10649 -1;10884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01147 P002.0680;04914 P002.0668;05234 P002.0654;05248 P002.0669;05895 P002.0655;08239 P002.067\
    0;08357 P002.0658;08670 P002.0671;08928 P002.0659;08253 P002.0672;08691 P002.0662;08371 P002.0\
    673;08949 P002.0663;10366 P002.0674;10635 P002.0666;10649 P002.0675;10884 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1736383) 16777216, degreeTerms% "01141 1;01144 -\
    1;05080 -1;05511 -1;06081 -1;06424 -1;08239 -1;08357 -1;08670 -1;08928 -1;09513 -1;09624 -1;09\
    638 -1;10226 -1;10366 -1;10635 -1;10649 -1;10884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01144 P002.0680;05080 P002.0676;05511 P002.0656;06081 P002.0677;06424 P002.0657;08239 P002.067\
    0;08357 P002.0658;08670 P002.0671;08928 P002.0659;09513 P002.0678;09624 P002.0664;09638 P002.0\
    679;10226 P002.0665;10366 P002.0674;10635 P002.0666;10649 P002.0675;10884 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01141 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2412501) 33554432, degreeTerms% "01141 1;01142 -\
    1;05087 -1;06087 -1;05518 -1;06438 -1;08253 -1;08691 -1;08371 -1;08949 -1;09513 -1;09624 -1;09\
    638 -1;10226 -1;10366 -1;10635 -1;10649 -1;10884 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01142 P002.0680;05087 P002.0683;06087 P002.0660;05518 P002.0682;06438 P002.0661;08253 P002.067\
    2;08691 P002.0662;08371 P002.0673;08949 P002.0663;09513 P002.0678;09624 P002.0664;09638 P002.0\
    679;10226 P002.0665;10366 P002.0674;10635 P002.0666;10649 P002.0675;10884 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-447331) 16777216, degreeTerms% "00075 1;00079 -\
    1;00292 -1;00601 -1;00531 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00079 P001.0443;00292 P001.0477;00531 P001.0604;00601 P001.0479;00684 P001.0602"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1270765) 67108864, degreeTerms% "00075 1;00076 \
    -1;00462 -1;00601 -1;00588 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0443;00462 P001.0483;00588 P001.0482;00601 P001.0479;00684 P001.0602"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, degreeTerms% "00075 1;00085 \
    -1;00282 -1;00531 -1;00588 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00085 P001.0443;00282 P001.0481;00531 P001.0604;00588 P001.0482;00684 P001.0602"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-850171) 33554432, degreeTerms% "00450 1;00453 -\
    1;01177 -1;01667 -1;02208 -1;02394 -1;02732 -1;03065 -1;03265 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00453 P001.0481;01177 P001.0580;01667 P001.0525;02208 P001.0532;02394 P001.0526;02732 P001.058\
    1;03065 P001.0570;03265 P001.0534;03511 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-405629) 67108864, degreeTerms% "00450 1;00462 \
    -1;00989 -1;01667 -1;01663 -1;02394 -1;02494 -1;03065 -1;03056 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00462 P001.0481;00989 P001.0523;01663 P001.0524;01667 P001.0525;02394 P001.0526;02494 P001.052\
    7;03056 P001.0528;03065 P001.0570;03511 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-473491) 67108864, degreeTerms% "00450 1;00456 \
    -1;01168 -1;02208 -1;01663 -1;02394 -1;02718 -1;03265 -1;03056 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00456 P001.0481;01168 P001.0531;01663 P001.0524;02208 P001.0532;02394 P001.0526;02718 P001.053\
    3;03056 P001.0528;03265 P001.0534;03511 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3059563) 67108864, degreeTerms% "00450 1;0045\
    1 -1;02015 -1;02732 -1;02494 -1;03065 -1;02718 -1;03265 -1;03056 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00451 P001.0481;02015 P001.0537;02494 P001.0527;02718 P001.0533;03056 P001.0528;02732 P001.058\
    1;03065 P001.0570;03265 P001.0534;03511 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-441875) 16777216, degreeTerms% "00273 1;00292 \
    -1;00880 -1;01530 -1;01449 -1;02279 -1;02421 -1;02930 -1;02786 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00292 P001.0481;00880 P001.0523;01449 P002.0684;01530 P001.0525;02279 P002.0685;02421 P001.052\
    7;02786 P001.0528;02930 P001.0529;03338 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-880619) 67108864, degreeTerms% "00273 1;00276 \
    -1;01172 -1;01530 -1;02034 -1;02279 -1;02727 -1;02930 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00276 P001.0481;01172 P001.0535;01530 P001.0525;02034 P001.0532;02279 P002.0685;02727 P001.053\
    6;02930 P001.0529;03092 P001.0534;03338 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (297797) 16777216, degreeTerms% "00273 1;00282 -\
    1;01111 -1;01449 -1;02034 -1;02279 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00282 P001.0481;01111 P001.0572;01449 P002.0684;02034 P001.0532;02279 P002.0685;02553 P001.057\
    3;02786 P001.0528;03092 P001.0534;03338 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00480




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (301697) 67108864, degreeTerms% "00273 1;0027\
    4 -1;01957 -1;02421 -1;02727 -1;02930 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00274 P001.0481;01957 P001.0537;02421 P001.0527;02553 P001.0573;02786 P001.0528;02727 P001.053\
    6;02930 P001.0529;03092 P001.0534;03338 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2715135) 67108864, degreeTerms% "01162 1;01177 \
    -1;03998 -1;04272 -1;05262 -1;05905 -1;05581 -1;06508 -1;08392 -1;08970 -1;06189 -1;06634 -1;0\
    8838 -1;09048 -1;09666 -1;10247 -1;10656 -1;10891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01177 P002.0680;03998 P002.0652;04272 P002.0653;05262 P002.0654;05905 P002.0655;05581 P002.065\
    6;06508 P002.0657;08392 P002.0658;08970 P002.0659;06189 P002.0660;06634 P002.0661;08838 P002.0\
    662;09048 P002.0663;09666 P002.0686;10247 P002.0687;10656 P002.0666;10891 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1467471) 67108864, degreeTerms% "01162 1;01172 \
    -1;04050 -1;04272 -1;05367 -1;05905 -1;06106 -1;06508 -1;08712 -1;08970 -1;05665 -1;06634 -1;0\
    8438 -1;09048 -1;09732 -1;10247 -1;10705 -1;10891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01172 P002.0680;04050 P002.0681;04272 P002.0653;05367 P002.0669;05905 P002.0655;06106 P002.067\
    7;06508 P002.0657;08712 P002.0671;08970 P002.0659;05665 P002.0682;06634 P002.0661;08438 P002.0\
    673;09048 P002.0663;09732 P002.0679;10247 P002.0687;10705 P002.0675;10891 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-641753) 33554432, degreeTerms% "01162 1;01168 -\
    1;04904 -1;05262 -1;05367 -1;05905 -1;08227 -1;08392 -1;08712 -1;08970 -1;08296 -1;08838 -1;08\
    438 -1;09048 -1;10373 -1;10656 -1;10705 -1;10891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01168 P002.0680;04904 P002.0688;05262 P002.0654;05367 P002.0669;05905 P002.0655;08227 P002.068\
    9;08392 P002.0658;08712 P002.0671;08970 P002.0659;08296 P002.0672;08838 P002.0662;08438 P002.0\
    673;09048 P002.0663;10373 P002.0674;10656 P002.0666;10705 P002.0675;10891 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-76527) 16777216, degreeTerms% "01162 1;0116\
    5 -1;05108 -1;05581 -1;06106 -1;06508 -1;08227 -1;08392 -1;08712 -1;08970 -1;09574 -1;0966\
    6 -1;09732 -1;10247 -1;10373 -1;10656 -1;10705 -1;10891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01165 P002.0680;05108 P002.0676;05581 P002.0656;06106 P002.0677;06508 P002.0657;08227 P002.068\
    9;08392 P002.0658;08712 P002.0671;08970 P002.0659;09574 P002.0678;09666 P002.0686;09732 P002.0\
    679;10247 P002.0687;10373 P002.0674;10656 P002.0666;10705 P002.0675;10891 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01162 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1355273) 67108864, degreeTerms% "01162 1;01163 \
    -1;05206 -1;06189 -1;05665 -1;06634 -1;08296 -1;08838 -1;08438 -1;09048 -1;09574 -1;09666 -1;0\
    9732 -1;10247 -1;10373 -1;10656 -1;10705 -1;10891 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01163 P002.0680;05206 P002.0683;06189 P002.0660;05665 P002.0682;06634 P002.0661;08296 P002.067\
    2;08838 P002.0662;08438 P002.0673;09048 P002.0663;09574 P002.0678;09666 P002.0686;09732 P002.0\
    679;10247 P002.0687;10373 P002.0674;10656 P002.0666;10705 P002.0675;10891 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1309631) 67108864, degreeTerms% "00332 1;00351 \
    -1;00910 -1;01567 -1;01486 -1;02311 -1;02437 -1;02949 -1;02820 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00351 P001.0481;00910 P001.0523;01486 P002.0684;01567 P001.0525;02311 P002.0685;02437 P001.052\
    7;02820 P001.0528;02949 P001.0529;03375 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4125309) 33554432, degreeTerms% "00332 1;00335 \
    -1;01193 -1;01567 -1;02071 -1;02311 -1;02651 -1;02949 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00335 P001.0481;01193 P001.0535;01567 P001.0525;02071 P001.0532;02311 P002.0685;02651 P001.053\
    6;02949 P001.0529;03129 P001.0534;03375 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-778217) 33554432, degreeTerms% "00332 1;00341 -\
    1;01147 -1;01486 -1;02071 -1;02311 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00341 P001.0481;01147 P001.0572;01486 P002.0684;02071 P001.0532;02311 P002.0685;02566 P001.057\
    3;02820 P001.0528;03129 P001.0534;03375 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-150943) 4194304, degreeTerms% "00332 1;0033\
    3 -1;01867 -1;02437 -1;02651 -1;02949 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00333 P001.0481;01867 P001.0537;02437 P001.0527;02566 P001.0573;02820 P001.0528;02651 P001.053\
    6;02949 P001.0529;03129 P001.0534;03375 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-525289) 67108864, degreeTerms% "01183 1;01198 \
    -1;04004 -1;04285 -1;05276 -1;05918 -1;05588 -1;06515 -1;08398 -1;08976 -1;06175 -1;06620 -1;0\
    8845 -1;09055 -1;09673 -1;10254 -1;10663 -1;10898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01198 P002.0680;04004 P002.0652;04285 P002.0653;05276 P002.0654;05918 P002.0655;05588 P002.065\
    6;06515 P002.0657;08398 P002.0658;08976 P002.0659;06175 P002.0660;06620 P002.0661;08845 P002.0\
    662;09055 P002.0663;09673 P002.0664;10254 P002.0665;10663 P002.0666;10898 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3881983) 33554432, degreeTerms% "01183 1;0\
    1193 -1;04056 -1;04285 -1;05374 -1;05918 -1;06112 -1;06515 -1;08719 -1;08976 -1;05651 -1;0\
    6620 -1;08445 -1;09055 -1;09713 -1;10254 -1;10712 -1;10898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01193 P002.0680;04056 P002.0681;04285 P002.0653;05374 P002.0669;05918 P002.0655;06112 P002.067\
    7;06515 P002.0657;08719 P002.0671;08976 P002.0659;05651 P002.0682;06620 P002.0661;08445 P002.0\
    673;09055 P002.0663;09713 P002.0679;10254 P002.0665;10712 P002.0675;10898 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-478401) 67108864, degreeTerms% "01183 1;01189 \
    -1;04914 -1;05276 -1;05374 -1;05918 -1;08239 -1;08398 -1;08719 -1;08976 -1;08301 -1;08845 -1;0\
    8445 -1;09055 -1;10380 -1;10663 -1;10712 -1;10898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01189 P002.0680;04914 P002.0688;05276 P002.0654;05374 P002.0669;05918 P002.0655;08239 P002.068\
    9;08398 P002.0658;08719 P002.0671;08976 P002.0659;08301 P002.0672;08845 P002.0662;08445 P002.0\
    673;09055 P002.0663;10380 P002.0674;10663 P002.0666;10712 P002.0675;10898 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-11884121) 67108864, degreeTerms% "01183 1;\
    01186 -1;05115 -1;05588 -1;06112 -1;06515 -1;08239 -1;08398 -1;08719 -1;08976 -1;09541 -1;\
    09673 -1;09713 -1;10254 -1;10380 -1;10663 -1;10712 -1;10898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01186 P002.0680;05115 P002.0676;05588 P002.0656;06112 P002.0677;06515 P002.0657;08239 P002.068\
    9;08398 P002.0658;08719 P002.0671;08976 P002.0659;09541 P002.0678;09673 P002.0664;09713 P002.0\
    679;10254 P002.0665;10380 P002.0674;10663 P002.0666;10712 P002.0675;10898 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01183 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2327333) 67108864, degreeTerms% "01183 1;01184 \
    -1;05185 -1;06175 -1;05651 -1;06620 -1;08301 -1;08845 -1;08445 -1;09055 -1;09541 -1;09673 -1;0\
    9713 -1;10254 -1;10380 -1;10663 -1;10712 -1;10898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01184 P002.0680;05185 P002.0683;06175 P002.0660;05651 P002.0682;06620 P002.0661;08301 P002.067\
    2;08845 P002.0662;08445 P002.0673;09055 P002.0663;09541 P002.0678;09673 P002.0664;09713 P002.0\
    679;10254 P002.0665;10380 P002.0674;10663 P002.0666;10712 P002.0675;10898 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 \
    -1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00097 P001.0569;00386 P001.0477;00553 P001.0478;00654 P001.0479;00703 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00496




/-- The checked pattern represented by entry 0 of the degree certificate. -/
def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 -\
    1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00097 P001.0569;00386 P001.0477;00553 P001.0478;00654 P001.0479;00703 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-588451) 2097152, degreeTerms% "00096 1;0010\
    4 -1;00314 -1;00553 -2;00703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00104 P001.0443;00314 P001.0481;00553 P001.0478;00553 P001.0482;00703 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-730105) 16777216, degreeTerms% "00367 1;00370 -\
    1;01211 -1;01588 -1;02092 -1;02330 -1;02745 -1;03006 -1;03200 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00370 P001.0481;01211 P001.0535;01588 P001.0525;02092 P001.0532;02330 P001.0526;02745 P001.053\
    6;03006 P001.0529;03200 P001.0534;03446 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-68123) 67108864, degreeTerms% "00367 1;0038\
    6 -1;00929 -1;01588 -1;01505 -1;02330 -1;02462 -1;03006 -1;02883 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00386 P001.0481;00929 P001.0523;01505 P001.0524;01588 P001.0525;02330 P001.0526;02462 P001.052\
    7;02883 P001.0528;03006 P001.0529;03446 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (38159) 524288, degreeTerms% "00367 1;00376 -1;01\
    126 -1;02092 -1;01505 -1;02330 -1;02587 -1;03200 -1;02883 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00376 P001.0481;01126 P001.0531;01505 P001.0524;02092 P001.0532;02330 P001.0526;02587 P001.053\
    3;02883 P001.0528;03200 P001.0534;03446 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2288943) 67108864, degreeTerms% "00367 1;00368 \
    -1;01994 -1;02745 -1;02462 -1;03006 -1;02587 -1;03200 -1;02883 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00368 P001.0481;01994 P001.0537;02462 P001.0527;02587 P001.0533;02883 P001.0528;02745 P001.053\
    6;03006 P001.0529;03200 P001.0534;03446 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (628961) 67108864, degreeTerms% "01204 1;0121\
    1 -1;04011 -1;04292 -1;05283 -1;05925 -1;05602 -1;06536 -2;08404 -1;08988 -2;06125 -1;0873\
    3 -1;09699 -1;10271 -1;10670 -1;10905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01211 P002.0651;04011 P002.0652;04292 P002.0653;05283 P002.0654;05925 P002.0655;05602 P002.065\
    6;06536 P002.0657;08404 P002.0658;08988 P002.0659;06125 P002.0660;06536 P002.0661;08733 P002.0\
    662;08988 P002.0663;09699 P002.0686;10271 P002.0687;10670 P002.0666;10905 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (628961) 67108864, degreeTerms% "01204 1;0121\
    1 -1;04011 -1;04292 -1;05283 -1;05925 -1;06125 -1;06536 -2;08733 -1;08988 -2;05602 -1;0840\
    4 -1;09699 -1;10271 -1;10670 -1;10905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01211 P002.0651;04011 P002.0652;04292 P002.0653;05283 P002.0654;05925 P002.0655;05602 P002.065\
    6;06536 P002.0657;08404 P002.0658;08988 P002.0659;06125 P002.0660;06536 P002.0661;08733 P002.0\
    662;08988 P002.0663;09699 P002.0686;10271 P002.0687;10670 P002.0666;10905 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2894925) 67108864, degreeTerms% "01204 1;01208 \
    -1;04909 -1;05283 -2;05925 -1;08246 -2;08404 -2;08733 -2;08988 -2;10387 -1;10670 -2;10905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01208 P002.0651;04909 P002.0690;05283 P002.0654;05283 P002.0669;05925 P002.0655;08246 P002.068\
    9;08404 P002.0658;08733 P002.0671;08988 P002.0659;08246 P002.0691;08733 P002.0662;08404 P002.0\
    673;08988 P002.0663;10387 P002.0674;10670 P002.0666;10670 P002.0675;10905 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-338641) 16777216, degreeTerms% "01204 1;01205 -\
    1;05136 -1;05602 -1;06125 -1;06536 -1;08246 -1;08404 -1;08733 -1;08988 -1;09581 -1;09699 -2;10\
    271 -1;10387 -1;10670 -2;10905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01205 P002.0651;05136 P002.0676;05602 P002.0656;06125 P002.0677;06536 P002.0657;08246 P002.068\
    9;08404 P002.0658;08733 P002.0671;08988 P002.0659;09581 P002.0678;09699 P002.0686;09699 P002.0\
    692;10271 P002.0687;10387 P002.0674;10670 P002.0666;10670 P002.0675;10905 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01204 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-338641) 16777216, degreeTerms% "01204 1;01205 \
    -1;05136 -1;06125 -1;05602 -1;06536 -1;08246 -1;08733 -1;08404 -1;08988 -1;09581 -1;09699 -2;1\
    0271 -1;10387 -1;10670 -2;10905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01205 P002.0651;05136 P002.0676;05602 P002.0656;06125 P002.0677;06536 P002.0657;08246 P002.068\
    9;08404 P002.0658;08733 P002.0671;08988 P002.0659;09581 P002.0678;09699 P002.0686;09699 P002.0\
    692;10271 P002.0687;10387 P002.0674;10670 P002.0666;10670 P002.0675;10905 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-17645233) 67108864, degreeTerms% "00426 1;0042\
    9 -1;01232 -1;01646 -1;02171 -1;02378 -1;02685 -1;02989 -1;03249 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00429 P001.0481;01232 P001.0580;01646 P001.0525;02171 P001.0532;02378 P001.0526;02685 P001.053\
    6;02989 P001.0570;03249 P001.0534;03495 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (3361291) 67108864, degreeTerms% "00426 1;00438 \
    -1;00975 -1;01646 -1;01642 -1;02378 -1;02480 -1;02989 -1;02980 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00438 P001.0481;00975 P001.0523;01642 P001.0524;01646 P001.0525;02378 P001.0526;02480 P001.057\
    7;02980 P001.0528;02989 P001.0570;03495 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-19547125) 67108864, degreeTerms% "00426 1;0043\
    2 -1;01223 -1;02171 -1;01642 -1;02378 -1;02676 -1;03249 -1;02980 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00432 P001.0481;01223 P001.0531;01642 P001.0524;02171 P001.0532;02378 P001.0526;02676 P001.057\
    3;02980 P001.0528;03249 P001.0534;03495 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2338553) 33554432, degreeTerms% "00426 1;00427 \
    -1;01888 -1;02685 -1;02480 -1;02989 -1;02676 -1;03249 -1;02980 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00427 P001.0481;01888 P001.0537;02480 P001.0577;02676 P001.0573;02980 P001.0528;02685 P001.053\
    6;02989 P001.0570;03249 P001.0534;03495 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01217 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-8421231) 67108864, degreeTerms% "01217 1;0\
    1232 -1;04017 -1;04301 -1;05290 -1;05934 -1;05595 -1;06529 -1;08411 -1;08995 -1;06150 -1;0\
    6571 -1;08775 -1;09014 -1;09692 -1;10264 -1;10677 -1;10910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01232 P002.0680;04017 P002.0652;04301 P002.0653;05290 P002.0654;05934 P002.0655;05595 P002.065\
    6;06529 P002.0657;08411 P002.0658;08995 P002.0659;06150 P002.0660;06571 P002.0661;08775 P002.0\
    662;09014 P002.0663;09692 P002.0686;10264 P002.0693;10677 P002.0666;10910 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00496
end
end
end
