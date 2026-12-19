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
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R002
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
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
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0076 -/
section
/- ENReplay.Batches.Degree.B0076 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04864


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-563115) 33554432, degreeTerms% "00280 1;00296 -\
    1;00884 -1;01454 -1;02429 -1;02797 -1;01527 -1;02284 -1;02928 -1;03342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00296 P001.0481;00884 P001.0566;01454 P001.0524;01527 P001.0525;02284 P001.0526;02429 P003.096\
    5;02797 P001.0528;02928 P001.0529;03342 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00280 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-551193) 16777216, degreeTerms% "00280 1;00283 -\
    1;01169 -1;02039 -1;02721 -1;03096 -1;01527 -1;02284 -1;02928 -1;03342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00283 P001.0481;01169 P001.0535;01527 P001.0525;02039 P001.0532;02284 P001.0526;02721 P001.053\
    6;02928 P001.0529;03096 P001.0534;03342 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-125897) 4194304, degreeTerms% "01960 1;0196\
    3 -1;05072 -1;06338 -1;07101 -1;08807 -1;08621 -1;09159 -1;11985 -1;12104 -1;09512 -1;1252\
    0 -1;09804 -1;12591 -1;12749 -1;13007 -1;13058 -1;13366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01963 P002.0921;05072 P002.0947;06338 P002.0924;07101 P002.0939;08807 P002.0925;08621 P002.094\
    8;09159 P002.0928;11985 P002.0941;12104 P002.0929;09512 P002.0949;12520 P002.0932;09804 P002.0\
    943;12591 P002.0933;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-124545) 8388608, degreeTerms% "01960 1;0197\
    2 -1;04541 -1;06338 -1;06166 -1;08807 -1;06399 -1;09159 -1;08868 -1;12104 -1;12290 -1;1252\
    0 -1;12339 -1;12591 -1;12567 -1;13007 -1;12711 -1;13366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01972 P002.0921;04541 P002.0922;06166 P002.0923;06338 P002.0924;08807 P002.0925;06399 P002.092\
    6;08868 P002.0927;09159 P002.0928;12104 P002.0929;12290 P002.0955;12339 P002.0931;12520 P002.0\
    932;12591 P002.0933;12567 P002.0934;12711 P002.0935;13007 P002.0936;13366 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1768383) 67108864, degreeTerms% "01960 1;01967 \
    -1;04786 -1;07101 -1;06166 -1;08807 -1;07157 -1;11985 -1;08868 -1;12104 -1;07218 -1;09804 -1;1\
    2339 -1;12591 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01967 P002.0921;04786 P002.0938;06166 P002.0923;07101 P002.0939;08807 P002.0925;07157 P002.094\
    0;08868 P002.0927;11985 P002.0941;12104 P002.0929;07218 P002.0942;12339 P002.0931;09804 P002.0\
    943;12591 P002.0933;09947 P002.0944;12711 P002.0935;13058 P002.0945;13366 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-801663) 33554432, degreeTerms% "01960 1;01962 -\
    1;05209 -1;08621 -1;06399 -1;09159 -1;07157 -1;11985 -1;08868 -1;12104 -1;09575 -1;12749 -1;12\
    567 -1;13007 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01962 P002.0921;05209 P002.0956;06399 P002.0926;07157 P002.0940;08868 P002.0927;08621 P002.094\
    8;09159 P002.0928;11985 P002.0941;12104 P002.0929;09575 P002.0952;12567 P002.0934;09947 P002.0\
    944;12711 P002.0935;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01960 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4278527) 67108864, degreeTerms% "01960 1;01961 \
    -1;06028 -1;09512 -1;12290 -1;12520 -1;07218 -1;09804 -1;12339 -1;12591 -1;09575 -1;12749 -1;1\
    2567 -1;13007 -1;09947 -1;13058 -1;12711 -1;13366 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01961 P002.0921;06028 P002.0951;12290 P002.0955;07218 P002.0942;12339 P002.0931;09512 P002.094\
    9;12520 P002.0932;09804 P002.0943;12591 P002.0933;09575 P002.0952;12567 P002.0934;09947 P002.0\
    944;12711 P002.0935;12749 P002.0950;13007 P002.0936;13058 P002.0945;13366 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1771389) 67108864, degreeTerms% "00279 1;00295 \
    -1;00883 -1;01453 -1;01526 -1;02283 -1;02427 -1;02795 -1;02927 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00295 P001.0481;00883 P001.0523;01453 P001.0524;01526 P001.0525;02283 P001.0526;02427 P001.052\
    7;02795 P001.0528;02927 P001.0529;03341 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-13933) 16777216, degreeTerms% "00279 1;0028\
    5 -1;01114 -1;01453 -1;02038 -1;02283 -1;02559 -1;02795 -1;03095 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00285 P001.0481;01114 P001.0572;01453 P001.0524;02038 P001.0532;02283 P001.0526;02559 P001.057\
    3;02795 P001.0528;03095 P001.0534;03341 P001.0530"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1055257) 67108864, degreeTerms% "00279 1;00282 -\
    1;01168 -1;01526 -1;02038 -1;02283 -1;02718 -1;02927 -1;03095 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00282 P001.0481;01168 P001.0535;01526 P001.0525;02038 P001.0532;02283 P001.0526;02718 P001.053\
    6;02927 P001.0529;03095 P001.0534;03341 P001.0530"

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
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00279 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1761653) 67108864, degreeTerms% "00279 1;00280 \
    -1;01960 -1;02427 -1;02559 -1;02795 -1;02718 -1;02927 -1;03095 -1;03341 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00280 P001.0481;01960 P001.0537;02427 P001.0527;02559 P001.0573;02795 P001.0528;02718 P001.053\
    6;02927 P001.0529;03095 P001.0534;03341 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-468289) 67108864, degreeTerms% "01108 1;01115 \
    -1;03969 -1;05494 -1;04256 -1;06406 -1;05215 -1;08339 -1;05885 -1;08910 -1;06070 -1;09615 -1;0\
    6404 -1;10218 -1;08657 -1;10623 -1;08909 -1;10873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01115 P002.0680;03969 P002.0681;04256 P002.0653;05215 P002.0669;05885 P002.0655;06070 P002.067\
    7;06404 P002.0657;08657 P002.0671;08909 P002.0659;05494 P002.0682;06406 P002.0661;08339 P002.0\
    673;08910 P002.0663;09615 P002.0679;10218 P002.0665;10623 P002.0675;10873 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (46603) 8388608, degreeTerms% "01108 1;01109 -1;\
    05071 -1;05494 -1;06072 -1;06406 -1;08229 -1;08339 -1;08658 -1;08910 -1;09510 -1;09615 -1;0961\
    4 -1;10218 -1;10355 -1;10623 -1;10622 -1;10873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01109 P002.0680;05071 P002.0683;06072 R002.0853;05494 P002.0682;06406 P002.0661;08229 P002.067\
    2;08658 P002.0662;08339 P002.0673;08910 P002.0663;09510 P002.0678;09614 P002.0664;09615 P002.0\
    679;10218 P002.0665;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-368847) 67108864, degreeTerms% "01108 1;01116 \
    -1;03968 -1;04256 -1;06072 -1;06406 -1;05214 -1;05885 -1;08658 -1;08910 -1;05491 -1;06404 -1;0\
    9614 -1;10218 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01116 P002.0651;03968 P005.1672;04256 P002.0653;05214 P002.0654;05885 P002.0655;05491 P002.065\
    6;06404 P002.0657;08338 P002.0658;08909 P002.0659;06072 R002.0853;06406 P002.0661;08658 P002.0\
    662;08910 P002.0663;09614 P002.0664;10218 P002.0665;10622 P002.0666;10873 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-270545) 33554432, degreeTerms% "01108 1;01112 \
    -1;04905 -1;05215 -1;08229 -1;08339 -1;05214 -1;05885 -1;08658 -1;08910 -1;08228 -1;08657 -1;1\
    0355 -1;10623 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01112 P002.0680;04905 P002.0668;05214 P002.0654;05215 P002.0669;05885 P002.0655;08228 P002.067\
    0;08338 P002.0658;08657 P002.0671;08909 P002.0659;08229 P002.0672;08658 P002.0662;08339 P002.0\
    673;08910 P002.0663;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01108 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-894869) 67108864, degreeTerms% "01108 1;01110 \
    -1;05067 -1;06070 -1;09510 -1;09615 -1;05491 -1;06404 -1;09614 -1;10218 -1;08228 -1;08657 -1;1\
    0355 -1;10623 -1;08338 -1;08909 -1;10622 -1;10873 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01110 P002.0651;05067 P002.0676;05491 P002.0656;06070 P002.0677;06404 P002.0657;08228 P002.067\
    0;08338 P002.0658;08657 P002.0671;08909 P002.0659;09510 P002.0678;09614 P002.0664;09615 P002.0\
    679;10218 P002.0665;10355 P002.0674;10622 P002.0666;10623 P002.0675;10873 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04880


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3343409) 67108864, degreeTerms% "05066 1;05\
    072 -1;16282 -1;16933 -1;17032 -1;18512 -1;18127 -1;18865 -1;21958 -1;22578 -1;18216 -1;22\
    181 -1;19053 -1;22754 -1;25668 -1;25875 -1;26027 -1;26784 -1;24159 -1;24225 -1;24711 -1;26\
    443 -1;26527 -1;26637 -1;28108 -1;28235 -1;27419 -1;28287 -1;27726 -1;28412 -1;28512 -1;28\
    633 -1;28754 -1;28898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05072 R002.0854;16282 R002.0855;16933 R002.0856;17032 R002.0857;18512 R002.0858;18127 R002.085\
    9;18865 R002.0860;21958 R002.0861;22578 R002.0862;18216 R002.0863;22181 R002.0864;19053 R002.0\
    865;22754 R002.0866;25668 R002.0867;25875 R002.0868;26027 R002.0869;26784 R002.0870;24159 R002\
    .0871;24225 R002.0872;24711 R002.0873;26443 R002.0874;26527 R002.0875;26637 R002.0876;28108 R0\
    02.0877;28235 R002.0878;27419 R002.0879;28287 R002.0880;27726 R002.0881;28412 R002.0882;28512 \
    R002.0883;28633 R002.0884;28754 R002.0885;28898 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1598807) 33554432, degreeTerms% "05066 1;05\
    071 -1;16427 -1;16933 -1;18386 -1;18512 -1;18457 -1;18865 -1;22522 -1;22578 -1;22050 -1;22\
    181 -1;22678 -1;22754 -1;25838 -1;25875 -1;26718 -1;26784 -1;22175 -1;24225 -1;25762 -1;26\
    443 -1;26096 -1;26637 -1;28169 -1;28235 -1;28256 -1;28287 -1;28346 -1;28412 -1;28567 -1;28\
    633 -1;28820 -1;28898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05071 R002.0854;16427 R002.0887;16933 R002.0856;18386 R002.0888;18512 R002.0858;18457 R002.088\
    9;18865 R002.0860;22522 R002.0890;22578 R002.0862;22050 R002.0891;22181 R002.0864;22678 R002.0\
    892;22754 R002.0866;25838 R002.0893;25875 R002.0868;26718 R002.0894;26784 R002.0870;22175 R002\
    .0895;24225 R002.0872;25762 R002.0896;26443 R002.0874;26096 R002.0897;26637 R002.0876;28169 R0\
    02.0898;28235 R002.0878;28256 R002.0899;28287 R002.0880;28346 R002.0900;28412 R002.0882;28567 \
    R002.0901;28633 R002.0884;28820 R002.0902;28898 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (677881) 33554432, degreeTerms% "05066 1;0507\
    0 -1;16694 -1;17032 -1;18386 -1;18512 -1;21822 -1;21958 -1;22522 -1;22578 -1;18938 -1;1905\
    3 -1;22678 -1;22754 -1;25982 -1;26027 -1;26718 -1;26784 -1;24480 -1;24711 -1;25762 -1;2644\
    3 -1;28074 -1;28108 -1;28169 -1;28235 -1;27465 -1;27726 -1;28346 -1;28412 -1;28688 -1;2875\
    4 -1;28820 -1;28898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05070 R002.0854;16694 R002.0903;17032 R002.0857;18386 R002.0888;18512 R002.0858;21822 R002.090\
    4;21958 R002.0861;22522 R002.0890;22578 R002.0862;18938 R002.0905;19053 R002.0865;22678 R002.0\
    892;22754 R002.0866;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;24480 R002\
    .0907;24711 R002.0873;25762 R002.0896;26443 R002.0874;28074 R002.0908;28108 R002.0877;28169 R0\
    02.0898;28235 R002.0878;27465 R002.0909;27726 R002.0881;28346 R002.0900;28412 R002.0882;28688 \
    R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-186993) 67108864, degreeTerms% "05066 1;05069 -\
    1;17929 -1;18127 -1;18457 -1;18865 -1;21822 -1;21958 -1;22522 -1;22578 -1;25620 -1;25668 -1;25\
    838 -1;25875 -1;25982 -1;26027 -1;26718 -1;26784 -1;25978 -1;26527 -1;26096 -1;26637 -1;28074 \
    -1;28108 -1;28169 -1;28235 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;28754 -1;28820 -1;2\
    8898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05069 R002.0854;17929 R002.0911;18127 R002.0859;18457 R002.0889;18865 R002.0860;21822 R002.090\
    4;21958 R002.0861;22522 R002.0890;22578 R002.0862;25620 R002.0912;25668 R002.0867;25838 R002.0\
    893;25875 R002.0868;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;25978 R002\
    .0913;26527 R002.0875;26096 R002.0897;26637 R002.0876;28074 R002.0908;28108 R002.0877;28169 R0\
    02.0898;28235 R002.0878;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 \
    R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3038259) 67108864, degreeTerms% "05066 1;05\
    068 -1;17991 -1;18216 -1;22050 -1;22181 -1;18938 -1;19053 -1;22678 -1;22754 -1;25620 -1;25\
    668 -1;25838 -1;25875 -1;25982 -1;26027 -1;26718 -1;26784 -1;27398 -1;27419 -1;28256 -1;28\
    287 -1;27465 -1;27726 -1;28346 -1;28412 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;28\
    754 -1;28820 -1;28898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05068 R002.0854;17991 R002.0915;18216 R002.0863;22050 R002.0891;22181 R002.0864;18938 R002.090\
    5;19053 R002.0865;22678 R002.0892;22754 R002.0866;25620 R002.0912;25668 R002.0867;25838 R002.0\
    893;25875 R002.0868;25982 R002.0906;26027 R002.0869;26718 R002.0894;26784 R002.0870;27398 R002\
    .0916;27419 R002.0879;28256 R002.0899;28287 R002.0880;27465 R002.0909;27726 R002.0881;28346 R0\
    02.0900;28412 R002.0882;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 \
    R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05066 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (159765) 4194304, degreeTerms% "05066 1;0506\
    7 -1;21797 -1;24159 -1;22175 -1;24225 -1;24480 -1;24711 -1;25762 -1;26443 -1;25978 -1;2652\
    7 -1;26096 -1;26637 -1;28074 -1;28108 -1;28169 -1;28235 -1;27398 -1;27419 -1;28256 -1;2828\
    7 -1;27465 -1;27726 -1;28346 -1;28412 -1;28457 -1;28512 -1;28567 -1;28633 -1;28688 -1;2875\
    4 -1;28820 -1;28898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05067 R002.0854;21797 R002.0917;24159 R002.0871;22175 R002.0895;24225 R002.0872;24480 R002.090\
    7;24711 R002.0873;25762 R002.0896;26443 R002.0874;25978 R002.0913;26527 R002.0875;26096 R002.0\
    897;26637 R002.0876;28074 R002.0908;28108 R002.0877;28169 R002.0898;28235 R002.0878;27398 R002\
    .0916;27419 R002.0879;28256 R002.0899;28287 R002.0880;27465 R002.0909;27726 R002.0881;28346 R0\
    02.0900;28412 R002.0882;28457 R002.0914;28512 R002.0883;28567 R002.0901;28633 R002.0884;28688 \
    R002.0910;28754 R002.0885;28820 R002.0902;28898 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-5580175) 67108864, degreeTerms% "00101 1;00107 \
    -1;00320 -1;00566 -1;00563 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0443;00320 P001.0481;00563 P001.0478;00566 P001.0482;00709 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1055513) 67108864, degreeTerms% "00101 1;00102 \
    -1;00389 -1;00566 -1;00647 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00102 P001.0443;00389 P001.0483;00566 P001.0482;00647 P001.0479;00709 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3247937) 33554432, degreeTerms% "00101 1;00104 \
    -1;00376 -1;00563 -1;00647 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00104 P001.0443;00376 P001.0477;00563 P001.0478;00647 P001.0479;00709 P001.0480"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-245783) 33554432, degreeTerms% "00374 1;00380 -\
    1;01137 -1;02604 -1;01510 -1;02894 -1;02097 -1;03204 -1;02335 -1;03450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00380 P001.0481;01137 P001.0531;01510 P001.0524;02097 P001.0532;02335 P001.0526;02604 P001.053\
    3;02894 P001.0528;03204 P001.0534;03450 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-234621) 4194304, degreeTerms% "00374 1;00375 -\
    1;02009 -1;02604 -1;02470 -1;02894 -1;02742 -1;03204 -1;03004 -1;03450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00375 P001.0481;02009 P001.0537;02470 P003.0965;02604 P001.0533;02894 P001.0528;02742 P001.053\
    6;03004 P001.0529;03204 P001.0534;03450 P001.0530"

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
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2931121) 67108864, degreeTerms% "00374 1;0039\
    0 -1;00933 -1;01510 -1;02470 -1;02894 -1;01585 -1;02335 -1;03004 -1;03450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00390 P001.0481;00933 P001.0566;01510 P001.0524;01585 P001.0525;02335 P001.0526;02470 P003.096\
    5;02894 P001.0528;03004 P001.0529;03450 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00374 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-958751) 67108864, degreeTerms% "00374 1;00377 \
    -1;01209 -1;02097 -1;02742 -1;03204 -1;01585 -1;02335 -1;03004 -1;03450 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00377 P001.0481;01209 P001.0535;01585 P001.0525;02097 P001.0532;02335 P001.0526;02742 P001.053\
    6;03004 P001.0529;03204 P001.0534;03450 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (14393) 2097152, degreeTerms% "01997 1;02000 -1;\
    05079 -1;06345 -1;07121 -1;08835 -1;08607 -1;09152 -1;11998 -1;12128 -1;09526 -1;12534 -1;0983\
    9 -1;12626 -1;12792 -1;13020 -1;13101 -1;13379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02000 P002.0921;05079 P002.0947;06345 P002.0924;07121 P002.0939;08835 P002.0925;08607 P002.094\
    8;09152 P002.0928;11998 P002.0941;12128 P002.0929;09526 P003.0960;12534 P003.0963;09839 P002.0\
    943;12626 P002.0933;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1316025) 67108864, degreeTerms% "01997 1;0\
    2009 -1;04552 -1;06345 -1;06186 -1;08835 -1;06378 -1;09152 -1;08882 -1;12128 -1;12307 -1;1\
    2534 -1;12357 -1;12626 -1;12574 -1;13020 -1;12718 -1;13379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02009 P002.0921;04552 P002.0922;06186 P002.0923;06345 P002.0924;08835 P002.0925;06378 P002.092\
    6;08882 P002.0927;09152 P002.0928;12128 P002.0929;12307 P002.0955;12357 P002.0931;12534 P003.0\
    963;12626 P002.0933;12574 P003.0964;12718 P002.0935;13020 P002.0936;13379 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-443403) 16777216, degreeTerms% "01997 1;02004 \
    -1;04813 -1;07121 -1;06186 -1;08835 -1;07170 -1;11998 -1;08882 -1;12128 -1;07243 -1;09839 -1;1\
    2357 -1;12626 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02004 P002.0921;04813 P002.0938;06186 P002.0923;07121 P002.0939;08835 P002.0925;07170 P002.094\
    0;08882 P002.0927;11998 P002.0941;12128 P002.0929;07243 P002.0942;12357 P002.0931;09839 P002.0\
    943;12626 P002.0933;09961 P002.0944;12718 P002.0935;13101 P002.0945;13379 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04896


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3379823) 67108864, degreeTerms% "01997 1;01999 \
    -1;05139 -1;08607 -1;06378 -1;09152 -1;07170 -1;11998 -1;08882 -1;12128 -1;09582 -1;12792 -1;1\
    2574 -1;13020 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01999 P002.0921;05139 P002.0956;06378 P002.0926;07170 P002.0940;08882 P002.0927;08607 P002.094\
    8;09152 P002.0928;11998 P002.0941;12128 P002.0929;09582 P002.0952;12574 P003.0964;09961 P002.0\
    944;12718 P002.0935;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01997 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2959499) 67108864, degreeTerms% "01997 1;01998 \
    -1;06048 -1;09526 -1;12307 -1;12534 -1;07243 -1;09839 -1;12357 -1;12626 -1;09582 -1;12792 -1;1\
    2574 -1;13020 -1;09961 -1;13101 -1;12718 -1;13379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01998 P002.0921;06048 P002.0951;12307 P002.0955;07243 P002.0942;12357 P002.0931;09526 P003.096\
    0;12534 P003.0963;09839 P002.0943;12626 P002.0933;09582 P002.0952;12574 P003.0964;09961 P002.0\
    944;12718 P002.0935;12792 P002.0950;13020 P002.0936;13101 P002.0945;13379 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (3903511) 33554432, degreeTerms% "00308 1;00320 -\
    1;00896 -1;01472 -1;01468 -1;02298 -1;02450 -1;02850 -1;02841 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00320 P001.0481;00896 P001.0523;01468 P001.0524;01472 P001.0525;02298 P001.0526;02450 P001.052\
    7;02841 P001.0528;02850 P001.0570;03359 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (100311) 2097152, degreeTerms% "00308 1;00311 -1;\
    01130 -1;01472 -1;02055 -1;02298 -1;02596 -1;02850 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00311 P001.0481;01130 P001.0535;01472 P001.0525;02055 P001.0532;02298 P001.0526;02596 P001.053\
    6;02850 P001.0570;03113 P001.0534;03359 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (116369) 33554432, degreeTerms% "00308 1;0031\
    4 -1;01126 -1;01468 -1;02055 -1;02298 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00314 P001.0481;01126 P001.0572;01468 P001.0524;02055 P001.0532;02298 P001.0526;02587 P001.057\
    3;02841 P001.0528;03113 P001.0534;03359 P001.0530"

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
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00308 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-5368535) 67108864, degreeTerms% "00308 1;00309 \
    -1;01978 -1;02450 -1;02596 -1;02850 -1;02587 -1;02841 -1;03113 -1;03359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00309 P001.0481;01978 P001.0537;02450 P001.0527;02587 P001.0573;02841 P001.0528;02596 P001.053\
    6;02850 P001.0570;03113 P001.0534;03359 P001.0530"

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
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-278047) 16777216, degreeTerms% "01123 1;01137 -\
    1;03975 -1;05508 -1;04261 -1;06420 -1;05222 -1;08352 -1;05890 -1;08923 -1;06095 -1;09634 -1;06\
    446 -1;10236 -1;08685 -1;10630 -1;08943 -1;10879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01137 P002.0680;03975 P002.0652;04261 P002.0653;05222 P002.0654;05890 P002.0655;05508 P002.065\
    6;06420 P002.0657;08352 P002.0658;08923 P002.0659;06095 P002.0660;06446 P002.0661;08685 P002.0\
    662;08943 P002.0663;09634 P002.0664;10236 P002.0665;10630 P002.0666;10879 P002.0667"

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
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (2173483) 67108864, degreeTerms% "01123 1;01125 -\
    1;05078 -1;05508 -1;06078 -1;06420 -1;08236 -1;08352 -1;08665 -1;08923 -1;09523 -1;09634 -1;09\
    647 -1;10236 -1;10361 -1;10630 -1;10643 -1;10879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01125 P002.0680;05078 P002.0676;05508 P002.0656;06078 R002.0918;06420 P002.0657;08236 P002.067\
    0;08352 P002.0658;08665 P002.0671;08923 P002.0659;09523 P002.0678;09634 P002.0664;09647 P002.0\
    679;10236 P002.0665;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-11101) 16777216, degreeTerms% "01123 1;0113\
    2 -1;03987 -1;04261 -1;06078 -1;06420 -1;05242 -1;05890 -1;08665 -1;08923 -1;05526 -1;0644\
    6 -1;09647 -1;10236 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01132 P002.0680;03987 R002.0919;04261 P002.0653;05242 P002.0669;05890 P002.0655;06078 R002.091\
    8;06420 P002.0657;08665 P002.0671;08923 P002.0659;05526 P002.0682;06446 P002.0661;08365 P002.0\
    673;08943 P002.0663;09647 P002.0679;10236 P002.0665;10643 P002.0675;10879 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (721677) 33554432, degreeTerms% "01123 1;0112\
    8 -1;04911 -1;05222 -1;08236 -1;08352 -1;05242 -1;05890 -1;08665 -1;08923 -1;08247 -1;0868\
    5 -1;10361 -1;10630 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01128 P002.0680;04911 P002.0668;05222 P002.0654;05242 P002.0669;05890 P002.0655;08236 P002.067\
    0;08352 P002.0658;08665 P002.0671;08923 P002.0659;08247 P002.0672;08685 P002.0662;08365 P002.0\
    673;08943 P002.0663;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01123 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1167257) 33554432, degreeTerms% "01123 1;0\
    1124 -1;05102 -1;06095 -1;09523 -1;09634 -1;05526 -1;06446 -1;09647 -1;10236 -1;08247 -1;0\
    8685 -1;10361 -1;10630 -1;08365 -1;08943 -1;10643 -1;10879 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01124 P002.0680;05102 P002.0683;06095 P002.0660;05526 P002.0682;06446 P002.0661;08247 P002.067\
    2;08685 P002.0662;08365 P002.0673;08943 P002.0663;09523 P002.0678;09634 P002.0664;09647 P002.0\
    679;10236 P002.0665;10361 P002.0674;10630 P002.0666;10643 P002.0675;10879 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2222215) 67108864, degreeTerms% "05073 1;0\
    5079 -1;16283 -1;16934 -1;17033 -1;18514 -1;18120 -1;18860 -1;21959 -1;22580 -1;18218 -1;2\
    2183 -1;19055 -1;22756 -1;25670 -1;25876 -1;26029 -1;26785 -1;24161 -1;24228 -1;24714 -1;2\
    6446 -1;26522 -1;26632 -1;28109 -1;28236 -1;27422 -1;28288 -1;27729 -1;28413 -1;28513 -1;2\
    8634 -1;28755 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05079 R002.0854;16283 R002.0855;16934 R002.0856;17033 R002.0857;18514 R002.0858;18120 R002.085\
    9;18860 R002.0860;21959 R002.0861;22580 R002.0862;18218 R002.0863;22183 R002.0864;19055 R002.0\
    865;22756 R002.0866;25670 R002.0867;25876 R002.0868;26029 R002.0869;26785 R002.0870;24161 R002\
    .0871;24228 R002.0872;24714 R002.0873;26446 R002.0874;26522 R002.0875;26632 R002.0876;28109 R0\
    02.0877;28236 R002.0878;27422 R002.0879;28288 R002.0880;27729 R002.0881;28413 R002.0882;28513 \
    R002.0883;28634 R002.0884;28755 R002.0885;28899 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-804917) 67108864, degreeTerms% "05073 1;05\
    078 -1;16428 -1;16934 -1;18387 -1;18514 -1;18453 -1;18860 -1;22523 -1;22580 -1;22051 -1;22\
    183 -1;22679 -1;22756 -1;25839 -1;25876 -1;26719 -1;26785 -1;22176 -1;24228 -1;25764 -1;26\
    446 -1;26087 -1;26632 -1;28170 -1;28236 -1;28257 -1;28288 -1;28347 -1;28413 -1;28568 -1;28\
    634 -1;28821 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05078 R002.0854;16428 R002.0887;16934 R002.0856;18387 R002.0888;18514 R002.0858;18453 R002.088\
    9;18860 R002.0860;22523 R002.0890;22580 R002.0862;22051 R002.0891;22183 R002.0864;22679 R002.0\
    892;22756 R002.0866;25839 R002.0920;25876 R002.0868;26719 R002.0894;26785 R002.0870;22176 R002\
    .0895;24228 R002.0872;25764 R002.0896;26446 R002.0874;26087 R002.0897;26632 R002.0876;28170 R0\
    02.0898;28236 R002.0878;28257 R002.0899;28288 R002.0880;28347 R002.0900;28413 R002.0882;28568 \
    R002.0901;28634 R002.0884;28821 R002.0902;28899 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1513557) 67108864, degreeTerms% "05073 1;0\
    5077 -1;16698 -1;17033 -1;18387 -1;18514 -1;21823 -1;21959 -1;22523 -1;22580 -1;18939 -1;1\
    9055 -1;22679 -1;22756 -1;25983 -1;26029 -1;26719 -1;26785 -1;24485 -1;24714 -1;25764 -1;2\
    6446 -1;28075 -1;28109 -1;28170 -1;28236 -1;27470 -1;27729 -1;28347 -1;28413 -1;28689 -1;2\
    8755 -1;28821 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05077 R002.0854;16698 R002.0903;17033 R002.0857;18387 R002.0888;18514 R002.0858;21823 R002.090\
    4;21959 R002.0861;22523 R002.0890;22580 R002.0862;18939 R002.0905;19055 R002.0865;22679 R002.0\
    892;22756 R002.0866;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;24485 R002\
    .0907;24714 R002.0873;25764 R002.0896;26446 R002.0874;28075 R002.0908;28109 R002.0877;28170 R0\
    02.0898;28236 R002.0878;27470 R002.0909;27729 R002.0881;28347 R002.0900;28413 R002.0882;28689 \
    R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (16745) 4194304, degreeTerms% "05073 1;0507\
    6 -1;17925 -1;18120 -1;18453 -1;18860 -1;21823 -1;21959 -1;22523 -1;22580 -1;25621 -1;2567\
    0 -1;25839 -1;25876 -1;25983 -1;26029 -1;26719 -1;26785 -1;25971 -1;26522 -1;26087 -1;2663\
    2 -1;28075 -1;28109 -1;28170 -1;28236 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;2875\
    5 -1;28821 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05076 R002.0854;17925 R002.0911;18120 R002.0859;18453 R002.0889;18860 R002.0860;21823 R002.090\
    4;21959 R002.0861;22523 R002.0890;22580 R002.0862;25621 R002.0912;25670 R002.0867;25839 R002.0\
    920;25876 R002.0868;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;25971 R002\
    .0913;26522 R002.0875;26087 R002.0897;26632 R002.0876;28075 R002.0908;28109 R002.0877;28170 R0\
    02.0898;28236 R002.0878;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 \
    R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1044447) 67108864, degreeTerms% "05073 1;0\
    5075 -1;17992 -1;18218 -1;22051 -1;22183 -1;18939 -1;19055 -1;22679 -1;22756 -1;25621 -1;2\
    5670 -1;25839 -1;25876 -1;25983 -1;26029 -1;26719 -1;26785 -1;27400 -1;27422 -1;28257 -1;2\
    8288 -1;27470 -1;27729 -1;28347 -1;28413 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;2\
    8755 -1;28821 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05075 R002.0854;17992 R002.0915;18218 R002.0863;22051 R002.0891;22183 R002.0864;18939 R002.090\
    5;19055 R002.0865;22679 R002.0892;22756 R002.0866;25621 R002.0912;25670 R002.0867;25839 R002.0\
    920;25876 R002.0868;25983 R002.0906;26029 R002.0869;26719 R002.0894;26785 R002.0870;27400 R002\
    .0916;27422 R002.0879;28257 R002.0899;28288 R002.0880;27470 R002.0909;27729 R002.0881;28347 R0\
    02.0900;28413 R002.0882;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 \
    R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04912


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05073 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (495631) 16777216, degreeTerms% "05073 1;0507\
    4 -1;21798 -1;24161 -1;22176 -1;24228 -1;24485 -1;24714 -1;25764 -1;26446 -1;25971 -1;2652\
    2 -1;26087 -1;26632 -1;28075 -1;28109 -1;28170 -1;28236 -1;27400 -1;27422 -1;28257 -1;2828\
    8 -1;27470 -1;27729 -1;28347 -1;28413 -1;28458 -1;28513 -1;28568 -1;28634 -1;28689 -1;2875\
    5 -1;28821 -1;28899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05074 R002.0854;21798 R002.0917;24161 R002.0871;22176 R002.0895;24228 R002.0872;24485 R002.090\
    7;24714 R002.0873;25764 R002.0896;26446 R002.0874;25971 R002.0913;26522 R002.0875;26087 R002.0\
    897;26632 R002.0876;28075 R002.0908;28109 R002.0877;28170 R002.0898;28236 R002.0878;27400 R002\
    .0916;27422 R002.0879;28257 R002.0899;28288 R002.0880;27470 R002.0909;27729 R002.0881;28347 R0\
    02.0900;28413 R002.0882;28458 R002.0914;28513 R002.0883;28568 R002.0901;28634 R002.0884;28689 \
    R002.0910;28755 R002.0885;28821 R002.0902;28899 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-562823) 33554432, degreeTerms% "00338 1;00354 -\
    1;00914 -1;01490 -1;01563 -1;02315 -1;02440 -1;02829 -1;02946 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00354 P001.0481;00914 P001.0523;01490 P001.0524;01563 P001.0525;02315 P001.0526;02440 P001.057\
    7;02829 P001.0528;02946 P001.0570;03378 P001.0530"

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
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2256907) 67108864, degreeTerms% "00338 1;00344 \
    -1;01151 -1;01490 -1;02075 -1;02315 -1;02575 -1;02829 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00344 P001.0481;01151 P001.0572;01490 P001.0524;02075 P001.0532;02315 P001.0526;02575 P001.057\
    3;02829 P001.0528;03132 P001.0534;03378 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2770503) 67108864, degreeTerms% "00338 1;00341 \
    -1;01189 -1;01563 -1;02075 -1;02315 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00341 P001.0481;01189 P001.0535;01563 P001.0525;02075 P001.0532;02315 P001.0526;02642 P001.053\
    6;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00338 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (2189601) 67108864, degreeTerms% "00338 1;00339 -\
    1;01870 -1;02440 -1;02575 -1;02829 -1;02642 -1;02946 -1;03132 -1;03378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00339 P001.0481;01870 P001.0537;02440 P001.0577;02575 P001.0573;02829 P001.0528;02642 P001.053\
    6;02946 P001.0570;03132 P001.0534;03378 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-121889) 8388608, degreeTerms% "01144 1;0115\
    8 -1;03982 -1;05515 -1;04268 -1;06427 -1;05236 -1;08359 -1;05897 -1;08930 -1;06088 -1;0962\
    7 -1;06439 -1;10229 -1;08692 -1;10637 -1;08950 -1;10886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01158 P002.0680;03982 P002.0652;04268 P002.0653;05236 P002.0654;05897 P002.0655;05515 P002.065\
    6;06427 P002.0657;08359 P002.0658;08930 P002.0659;06088 P002.0660;06439 P002.0661;08692 P002.0\
    662;08950 P002.0663;09627 P002.0664;10229 P002.0665;10637 P002.0666;10886 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-637847) 33554432, degreeTerms% "01144 1;01146 -\
    1;05085 -1;05515 -1;06084 -1;06427 -1;08241 -1;08359 -1;08672 -1;08930 -1;09516 -1;09627 -1;09\
    640 -1;10229 -1;10368 -1;10637 -1;10650 -1;10886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01146 P002.0680;05085 P002.0676;05515 P002.0656;06084 R002.0918;06427 P002.0657;08241 P002.067\
    0;08359 P002.0658;08672 P002.0671;08930 P002.0659;09516 P002.0678;09627 P002.0664;09640 P002.0\
    679;10229 P002.0665;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-297465) 33554432, degreeTerms% "01144 1;01153 -\
    1;03993 -1;04268 -1;06084 -1;06427 -1;05249 -1;05897 -1;08672 -1;08930 -1;05519 -1;06439 -1;09\
    640 -1;10229 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01153 P002.0680;03993 R002.0919;04268 P002.0653;05249 P002.0669;05897 P002.0655;06084 R002.091\
    8;06427 P002.0657;08672 P002.0671;08930 P002.0659;05519 P002.0682;06439 P002.0661;08372 P002.0\
    673;08950 P002.0663;09640 P002.0679;10229 P002.0665;10650 P002.0675;10886 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-349159) 33554432, degreeTerms% "01144 1;01149 -\
    1;04916 -1;05236 -1;08241 -1;08359 -1;05249 -1;05897 -1;08672 -1;08930 -1;08254 -1;08692 -1;10\
    368 -1;10637 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01149 P002.0680;04916 P002.0668;05236 P002.0654;05249 P002.0669;05897 P002.0655;08241 P002.067\
    0;08359 P002.0658;08672 P002.0671;08930 P002.0659;08254 P002.0672;08692 P002.0662;08372 P002.0\
    673;08950 P002.0663;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01144 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-27895) 16777216, degreeTerms% "01144 1;0114\
    5 -1;05088 -1;06088 -1;09516 -1;09627 -1;05519 -1;06439 -1;09640 -1;10229 -1;08254 -1;0869\
    2 -1;10368 -1;10637 -1;08372 -1;08950 -1;10650 -1;10886 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01145 P002.0680;05088 P002.0683;06088 P002.0660;05519 P002.0682;06439 P002.0661;08254 P002.067\
    2;08692 P002.0662;08372 P002.0673;08950 P002.0663;09516 P002.0678;09627 P002.0664;09640 P002.0\
    679;10229 P002.0665;10368 P002.0674;10637 P002.0666;10650 P002.0675;10886 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-5391085) 67108864, degreeTerms% "05080 1;0\
    5086 -1;16284 -1;16936 -1;17034 -1;18515 -1;18129 -1;18867 -1;21960 -1;22581 -1;18219 -1;2\
    2184 -1;19056 -1;22757 -1;25671 -1;25877 -1;26030 -1;26786 -1;24160 -1;24227 -1;24713 -1;2\
    6445 -1;26528 -1;26638 -1;28110 -1;28237 -1;27421 -1;28289 -1;27728 -1;28414 -1;28514 -1;2\
    8635 -1;28756 -1;28900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05086 R002.0854;16284 R002.0855;16936 R002.0856;17034 R002.0857;18515 R002.0858;18129 R002.085\
    9;18867 R002.0860;21960 R002.0861;22581 R002.0862;18219 R002.0863;22184 R002.0864;19056 R002.0\
    865;22757 R002.0866;25671 R002.0867;25877 R002.0868;26030 R002.0869;26786 R002.0870;24160 R002\
    .0871;24227 R002.0872;24713 R002.0873;26445 R002.0874;26528 R002.0875;26638 R002.0876;28110 R0\
    02.0877;28237 R002.0878;27421 R002.0879;28289 R002.0880;27728 R002.0881;28414 R002.0882;28514 \
    R002.0883;28635 R002.0884;28756 R002.0885;28900 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-139315) 2097152, degreeTerms% "05080 1;05085 -\
    1;16429 -1;16936 -1;18388 -1;18515 -1;18458 -1;18867 -1;22524 -1;22581 -1;22052 -1;22184 -1;22\
    680 -1;22757 -1;25840 -1;25877 -1;26720 -1;26786 -1;22168 -1;24227 -1;25763 -1;26445 -1;26092 \
    -1;26638 -1;28171 -1;28237 -1;28258 -1;28289 -1;28348 -1;28414 -1;28569 -1;28635 -1;28822 -1;2\
    8900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05085 R002.0854;16429 R002.0887;16936 R002.0856;18388 R002.0888;18515 R002.0858;18458 R002.088\
    9;18867 R002.0860;22524 R002.0890;22581 R002.0862;22052 R002.0891;22184 R002.0864;22680 R002.0\
    892;22757 R002.0866;25840 R002.0893;25877 R002.0868;26720 R002.0894;26786 R002.0870;22168 R002\
    .0895;24227 R002.0872;25763 R002.0896;26445 R002.0874;26092 R002.0897;26638 R002.0876;28171 R0\
    02.0898;28237 R002.0878;28258 R002.0899;28289 R002.0880;28348 R002.0900;28414 R002.0882;28569 \
    R002.0901;28635 R002.0884;28822 R002.0902;28900 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1945747) 33554432, degreeTerms% "05080 1;05\
    084 -1;16699 -1;17034 -1;18388 -1;18515 -1;21824 -1;21960 -1;22524 -1;22581 -1;18940 -1;19\
    056 -1;22680 -1;22757 -1;25984 -1;26030 -1;26720 -1;26786 -1;24484 -1;24713 -1;25763 -1;26\
    445 -1;28076 -1;28110 -1;28171 -1;28237 -1;27469 -1;27728 -1;28348 -1;28414 -1;28690 -1;28\
    756 -1;28822 -1;28900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05084 R002.0854;16699 R002.0903;17034 R002.0857;18388 R002.0888;18515 R002.0858;21824 R002.090\
    4;21960 R002.0861;22524 R002.0890;22581 R002.0862;18940 R002.0905;19056 R002.0865;22680 R002.0\
    892;22757 R002.0866;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;24484 R002\
    .0907;24713 R002.0873;25763 R002.0896;26445 R002.0874;28076 R002.0908;28110 R002.0877;28171 R0\
    02.0898;28237 R002.0878;27469 R002.0909;27728 R002.0881;28348 R002.0900;28414 R002.0882;28690 \
    R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-98405) 67108864, degreeTerms% "05080 1;05083 -\
    1;17930 -1;18129 -1;18458 -1;18867 -1;21824 -1;21960 -1;22524 -1;22581 -1;25622 -1;25671 -1;25\
    840 -1;25877 -1;25984 -1;26030 -1;26720 -1;26786 -1;25974 -1;26528 -1;26092 -1;26638 -1;28076 \
    -1;28110 -1;28171 -1;28237 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;2\
    8900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05083 R002.0854;17930 R002.0911;18129 R002.0859;18458 R002.0889;18867 R002.0860;21824 R002.090\
    4;21960 R002.0861;22524 R002.0890;22581 R002.0862;25622 R002.0912;25671 R002.0867;25840 R002.0\
    893;25877 R002.0868;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;25974 R002\
    .0913;26528 R002.0875;26092 R002.0897;26638 R002.0876;28076 R002.0908;28110 R002.0877;28171 R0\
    02.0898;28237 R002.0878;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 \
    R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (215243) 16777216, degreeTerms% "05080 1;05082 -\
    1;17993 -1;18219 -1;22052 -1;22184 -1;18940 -1;19056 -1;22680 -1;22757 -1;25622 -1;25671 -1;25\
    840 -1;25877 -1;25984 -1;26030 -1;26720 -1;26786 -1;27399 -1;27421 -1;28258 -1;28289 -1;27469 \
    -1;27728 -1;28348 -1;28414 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;2\
    8900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05082 R002.0854;17993 R002.0915;18219 R002.0863;22052 R002.0891;22184 R002.0864;18940 R002.090\
    5;19056 R002.0865;22680 R002.0892;22757 R002.0866;25622 R002.0912;25671 R002.0867;25840 R002.0\
    893;25877 R002.0868;25984 R002.0906;26030 R002.0869;26720 R002.0894;26786 R002.0870;27399 R002\
    .0916;27421 R002.0879;28258 R002.0899;28289 R002.0880;27469 R002.0909;27728 R002.0881;28348 R0\
    02.0900;28414 R002.0882;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 \
    R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05080 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (178521) 67108864, degreeTerms% "05080 1;05081 -\
    1;21789 -1;24160 -1;22168 -1;24227 -1;24484 -1;24713 -1;25763 -1;26445 -1;25974 -1;26528 -1;26\
    092 -1;26638 -1;28076 -1;28110 -1;28171 -1;28237 -1;27399 -1;27421 -1;28258 -1;28289 -1;27469 \
    -1;27728 -1;28348 -1;28414 -1;28459 -1;28514 -1;28569 -1;28635 -1;28690 -1;28756 -1;28822 -1;2\
    8900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05081 R002.0854;21789 R002.0921;24160 R002.0871;22168 R002.0895;24227 R002.0872;24484 R002.090\
    7;24713 R002.0873;25763 R002.0896;26445 R002.0874;25974 R002.0913;26528 R002.0875;26092 R002.0\
    897;26638 R002.0876;28076 R002.0908;28110 R002.0877;28171 R002.0898;28237 R002.0878;27399 R002\
    .0916;27421 R002.0879;28258 R002.0899;28289 R002.0880;27469 R002.0909;27728 R002.0881;28348 R0\
    02.0900;28414 R002.0882;28459 R002.0914;28514 R002.0883;28569 R002.0901;28635 R002.0884;28690 \
    R002.0910;28756 R002.0885;28822 R002.0902;28900 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04912
end
end

/- ENReplay.Batches.Degree.B0077 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04928


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-576747) 16777216, degreeTerms% "00339 1;00345 -\
    1;01152 -1;02577 -1;01491 -1;02831 -1;02076 -1;03133 -1;02316 -1;03379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00345 P001.0481;01152 P001.0572;01491 P001.0524;02076 P001.0532;02316 P001.0526;02577 P001.057\
    3;02831 P001.0528;03133 P001.0534;03379 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-536755) 16777216, degreeTerms% "00339 1;00340 -\
    1;01882 -1;02577 -1;02444 -1;02831 -1;02645 -1;03133 -1;02948 -1;03379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00340 P001.0481;01882 P001.0537;02444 P001.0577;02577 P001.0573;02831 P001.0528;02645 P001.053\
    6;02948 P001.0570;03133 P001.0534;03379 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-870621) 16777216, degreeTerms% "00339 1;00355 -\
    1;00916 -1;01491 -1;02444 -1;02831 -1;01564 -1;02316 -1;02948 -1;03379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00355 P001.0481;00916 P001.0523;01491 P001.0524;01564 P001.0525;02316 P001.0526;02444 P001.057\
    7;02831 P001.0528;02948 P001.0570;03379 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00339 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-12058971) 67108864, degreeTerms% "00339 1;0034\
    2 -1;01190 -1;02076 -1;02645 -1;03133 -1;01564 -1;02316 -1;02948 -1;03379 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00342 P001.0481;01190 P001.0535;01564 P001.0525;02076 P001.0532;02316 P001.0526;02645 P001.053\
    6;02948 P001.0570;03133 P001.0534;03379 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-889521) 67108864, degreeTerms% "01870 1;01873 -\
    1;05093 -1;06233 -1;07107 -1;08681 -1;08561 -1;09116 -1;11956 -1;12045 -1;09518 -1;12526 -1;09\
    818 -1;12605 -1;12762 -1;12975 -1;13071 -1;13334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01873 P002.0921;05093 P002.0947;06233 P002.0924;07107 P002.0939;08681 P002.0925;08561 P002.094\
    8;09116 P002.0928;11956 P002.0941;12045 P002.0929;09518 P002.0949;12526 P002.0932;09818 P002.0\
    943;12605 P002.0933;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-989961) 33554432, degreeTerms% "01870 1;01882 -\
    1;04506 -1;06233 -1;06091 -1;08681 -1;06252 -1;09116 -1;08693 -1;12045 -1;12296 -1;12526 -1;12\
    346 -1;12605 -1;12550 -1;12975 -1;12679 -1;13334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01882 P002.0921;04506 P002.0922;06091 P002.0923;06233 P002.0924;08681 P002.0925;06252 P002.092\
    6;08693 P002.0927;09116 P002.0928;12045 P002.0929;12296 P002.0955;12346 P002.0931;12526 P002.0\
    932;12605 P002.0933;12550 P002.0934;12679 P002.0935;12975 P002.0936;13334 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-614279) 67108864, degreeTerms% "01870 1;01877 -\
    1;04761 -1;07107 -1;06091 -1;08681 -1;07137 -1;11956 -1;08693 -1;12045 -1;07230 -1;09818 -1;12\
    346 -1;12605 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01877 P002.0921;04761 P002.0938;06091 P002.0923;07107 P002.0939;08681 P002.0925;07137 P002.094\
    0;08693 P002.0927;11956 P002.0941;12045 P002.0929;07230 P002.0942;12346 P002.0931;09818 P002.0\
    943;12605 P002.0933;09912 P002.0944;12679 P002.0935;13071 P002.0945;13334 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (679449) 67108864, degreeTerms% "01870 1;0187\
    2 -1;05188 -1;08561 -1;06252 -1;09116 -1;07137 -1;11956 -1;08693 -1;12045 -1;09542 -1;1276\
    2 -1;12550 -1;12975 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01872 P002.0921;05188 P002.0956;06252 P002.0926;07137 P002.0940;08693 P002.0927;08561 P002.094\
    8;09116 P002.0928;11956 P002.0941;12045 P002.0929;09542 P002.0952;12550 P002.0934;09912 P002.0\
    944;12679 P002.0935;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01870 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-334659) 67108864, degreeTerms% "01870 1;01871 -\
    1;06041 -1;09518 -1;12296 -1;12526 -1;07230 -1;09818 -1;12346 -1;12605 -1;09542 -1;12762 -1;12\
    550 -1;12975 -1;09912 -1;13071 -1;12679 -1;13334 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01871 P002.0921;06041 P002.0951;12296 P002.0955;07230 P002.0942;12346 P002.0931;09518 P002.094\
    9;12526 P002.0932;09818 P002.0943;12605 P002.0933;09542 P002.0952;12550 P002.0934;09912 P002.0\
    944;12679 P002.0935;12762 P002.0950;12975 P002.0936;13071 P002.0945;13334 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-9967) 4194304, degreeTerms% "01142 1;01152 -1;0\
    3994 -1;05522 -1;04267 -1;06441 -1;05250 -1;08373 -1;05896 -1;08951 -1;06082 -1;09641 -1;0642\
    5 -1;10228 -1;08671 -1;10651 -1;08929 -1;10885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01152 P002.0680;03994 P002.0681;04267 P002.0653;05250 P002.0669;05896 P002.0655;06082 P002.067\
    7;06425 P002.0657;08671 P002.0671;08929 P002.0659;05522 P002.0682;06441 P002.0661;08373 P002.0\
    673;08951 P002.0663;09641 P002.0679;10228 P002.0665;10651 P002.0675;10885 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (39561) 4194304, degreeTerms% "01142 1;01143 -1;\
    05092 -1;05522 -1;06091 -1;06441 -1;08255 -1;08373 -1;08693 -1;08951 -1;09515 -1;09641 -1;0962\
    6 -1;10228 -1;10367 -1;10651 -1;10636 -1;10885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01143 P002.0680;05092 P002.0683;06091 P002.0660;05522 P002.0682;06441 P002.0661;08255 P002.067\
    2;08693 P002.0662;08373 P002.0673;08951 P002.0663;09515 P002.0678;09626 P002.0664;09641 P002.0\
    679;10228 P002.0665;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-98705) 16777216, degreeTerms% "01142 1;01157 -\
    1;03981 -1;04267 -1;06091 -1;06441 -1;05235 -1;05896 -1;08693 -1;08951 -1;05512 -1;06425 -1;09\
    626 -1;10228 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01157 P002.0680;03981 P002.0652;04267 P002.0653;05235 P002.0654;05896 P002.0655;05512 P002.065\
    6;06425 P002.0657;08358 P002.0658;08929 P002.0659;06091 P002.0660;06441 P002.0661;08693 P002.0\
    662;08951 P002.0663;09626 P002.0664;10228 P002.0665;10636 P002.0666;10885 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (945887) 67108864, degreeTerms% "01142 1;01148 -\
    1;04915 -1;05250 -1;08255 -1;08373 -1;05235 -1;05896 -1;08693 -1;08951 -1;08240 -1;08671 -1;10\
    367 -1;10651 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01148 P002.0680;04915 P002.0668;05235 P002.0654;05250 P002.0669;05896 P002.0655;08240 P002.067\
    0;08358 P002.0658;08671 P002.0671;08929 P002.0659;08255 P002.0672;08693 P002.0662;08373 P002.0\
    673;08951 P002.0663;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01142 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1103045) 33554432, degreeTerms% "01142 1;0\
    1145 -1;05081 -1;06082 -1;09515 -1;09641 -1;05512 -1;06425 -1;09626 -1;10228 -1;08240 -1;0\
    8671 -1;10367 -1;10651 -1;08358 -1;08929 -1;10636 -1;10885 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01145 P002.0680;05081 P002.0676;05512 P002.0656;06082 P002.0677;06425 P002.0657;08240 P002.067\
    0;08358 P002.0658;08671 P002.0671;08929 P002.0659;09515 P002.0678;09626 P002.0664;09641 P002.0\
    679;10228 P002.0665;10367 P002.0674;10636 P002.0666;10651 P002.0675;10885 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2333777) 33554432, degreeTerms% "05087 1;0\
    5093 -1;16285 -1;16937 -1;17035 -1;18516 -1;18130 -1;18868 -1;21961 -1;22582 -1;18220 -1;2\
    2185 -1;19058 -1;22759 -1;25673 -1;25881 -1;26032 -1;26791 -1;24148 -1;24215 -1;24715 -1;2\
    6431 -1;26501 -1;26611 -1;28114 -1;28238 -1;27423 -1;28293 -1;27731 -1;28415 -1;28515 -1;2\
    8636 -1;28757 -1;28901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05093 R002.0854;16285 R002.0855;16937 R002.0856;17035 R002.0857;18516 R002.0858;18130 R002.085\
    9;18868 R002.0860;21961 R002.0861;22582 R002.0862;18220 R002.0863;22185 R002.0864;19058 R002.0\
    865;22759 R002.0866;25673 R002.0867;25881 R002.0868;26032 R002.0869;26791 R002.0870;24148 R002\
    .0871;24215 R002.0872;24715 R002.0873;26431 R002.0874;26501 R002.0875;26611 R002.0876;28114 R0\
    02.0877;28238 R002.0878;27423 R002.0879;28293 R002.0880;27731 R002.0881;28415 R002.0882;28515 \
    R002.0883;28636 R002.0884;28757 R002.0885;28901 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-53793) 1048576, degreeTerms% "05087 1;0509\
    2 -1;16417 -1;16937 -1;18389 -1;18516 -1;18435 -1;18868 -1;22525 -1;22582 -1;22053 -1;2218\
    5 -1;22681 -1;22759 -1;25844 -1;25881 -1;26725 -1;26791 -1;22150 -1;24215 -1;25741 -1;2643\
    1 -1;26074 -1;26611 -1;28172 -1;28238 -1;28262 -1;28293 -1;28349 -1;28415 -1;28570 -1;2863\
    6 -1;28823 -1;28901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05092 R002.0854;16417 R002.0887;16937 R002.0856;18389 R002.0888;18516 R002.0858;18435 R002.088\
    9;18868 R002.0860;22525 R002.0890;22582 R002.0862;22053 R002.0891;22185 R002.0864;22681 R002.0\
    892;22759 R002.0866;25844 R002.0893;25881 R002.0868;26725 R002.0894;26791 R002.0870;22150 R002\
    .0895;24215 R002.0872;25741 R002.0896;26431 R002.0874;26074 R002.0897;26611 R002.0876;28172 R0\
    02.0898;28238 R002.0878;28262 R002.0899;28293 R002.0880;28349 R002.0900;28415 R002.0882;28570 \
    R002.0901;28636 R002.0884;28823 R002.0902;28901 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04944


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1672097) 67108864, degreeTerms% "05087 1;05091 -\
    1;16695 -1;17035 -1;18389 -1;18516 -1;21825 -1;21961 -1;22525 -1;22582 -1;18941 -1;19058 -1;22\
    681 -1;22759 -1;25986 -1;26032 -1;26725 -1;26791 -1;24481 -1;24715 -1;25741 -1;26431 -1;28080 \
    -1;28114 -1;28172 -1;28238 -1;27467 -1;27731 -1;28349 -1;28415 -1;28691 -1;28757 -1;28823 -1;2\
    8901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05091 R002.0854;16695 R002.0903;17035 R002.0857;18389 R002.0888;18516 R002.0858;21825 R002.090\
    4;21961 R002.0861;22525 R002.0890;22582 R002.0862;18941 R002.0905;19058 R002.0865;22681 R002.0\
    892;22759 R002.0866;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;24481 R002\
    .0907;24715 R002.0873;25741 R002.0896;26431 R002.0874;28080 R002.0908;28114 R002.0877;28172 R0\
    02.0898;28238 R002.0878;27467 R002.0909;27731 R002.0881;28349 R002.0900;28415 R002.0882;28691 \
    R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2161565) 67108864, degreeTerms% "05087 1;05\
    090 -1;17933 -1;18130 -1;18435 -1;18868 -1;21825 -1;21961 -1;22525 -1;22582 -1;25626 -1;25\
    673 -1;25844 -1;25881 -1;25986 -1;26032 -1;26725 -1;26791 -1;25962 -1;26501 -1;26074 -1;26\
    611 -1;28080 -1;28114 -1;28172 -1;28238 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28\
    757 -1;28823 -1;28901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05090 R002.0854;17933 R002.0911;18130 R002.0859;18435 R002.0889;18868 R002.0860;21825 R002.090\
    4;21961 R002.0861;22525 R002.0890;22582 R002.0862;25626 R002.0912;25673 R002.0867;25844 R002.0\
    893;25881 R002.0868;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;25962 R002\
    .0913;26501 R002.0875;26074 R002.0897;26611 R002.0876;28080 R002.0908;28114 R002.0877;28172 R0\
    02.0898;28238 R002.0878;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 \
    R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2274205) 67108864, degreeTerms% "05087 1;05\
    089 -1;17996 -1;18220 -1;22053 -1;22185 -1;18941 -1;19058 -1;22681 -1;22759 -1;25626 -1;25\
    673 -1;25844 -1;25881 -1;25986 -1;26032 -1;26725 -1;26791 -1;27399 -1;27423 -1;28262 -1;28\
    293 -1;27467 -1;27731 -1;28349 -1;28415 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28\
    757 -1;28823 -1;28901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05089 R002.0854;17996 R002.0915;18220 R002.0863;22053 R002.0891;22185 R002.0864;18941 R002.090\
    5;19058 R002.0865;22681 R002.0892;22759 R002.0866;25626 R002.0912;25673 R002.0867;25844 R002.0\
    893;25881 R002.0868;25986 R002.0906;26032 R002.0869;26725 R002.0894;26791 R002.0870;27399 R002\
    .0922;27423 R002.0879;28262 R002.0899;28293 R002.0880;27467 R002.0909;27731 R002.0881;28349 R0\
    02.0900;28415 R002.0882;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 \
    R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05087 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (1296625) 67108864, degreeTerms% "05087 1;05088 -\
    1;21789 -1;24148 -1;22150 -1;24215 -1;24481 -1;24715 -1;25741 -1;26431 -1;25962 -1;26501 -1;26\
    074 -1;26611 -1;28080 -1;28114 -1;28172 -1;28238 -1;27399 -1;27423 -1;28262 -1;28293 -1;27467 \
    -1;27731 -1;28349 -1;28415 -1;28460 -1;28515 -1;28570 -1;28636 -1;28691 -1;28757 -1;28823 -1;2\
    8901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05088 R002.0854;21789 R002.0917;24148 R002.0871;22150 R002.0895;24215 R002.0872;24481 R002.090\
    7;24715 R002.0873;25741 R002.0896;26431 R002.0874;25962 R002.0913;26501 R002.0875;26074 R002.0\
    897;26611 R002.0876;28080 R002.0908;28114 R002.0877;28172 R002.0898;28238 R002.0878;27399 R002\
    .0922;27423 R002.0879;28262 R002.0899;28293 R002.0880;27467 R002.0909;27731 R002.0881;28349 R0\
    02.0900;28415 R002.0882;28460 R002.0914;28515 R002.0883;28570 R002.0901;28636 R002.0884;28691 \
    R002.0910;28757 R002.0885;28823 R002.0902;28901 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1107085) 8388608, degreeTerms% "01923 1;01926 -\
    1;05100 -1;06310 -1;07127 -1;08772 -1;08587 -1;09140 -1;11973 -1;12075 -1;09533 -1;12544 -1;09\
    853 -1;12644 -1;12776 -1;12994 -1;13085 -1;13353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01926 P002.0921;05100 P002.0947;06310 P002.0924;07127 P002.0939;08772 P002.0925;08587 P002.094\
    8;09140 P002.0928;11973 P002.0941;12075 P002.0929;09533 P003.0960;12544 P003.0963;09853 P002.0\
    943;12644 P002.0933;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2696807) 33554432, degreeTerms% "01923 1;01935 \
    -1;04529 -1;06310 -1;06147 -1;08772 -1;06329 -1;09140 -1;08784 -1;12075 -1;12311 -1;12544 -1;1\
    2370 -1;12644 -1;12583 -1;12994 -1;12729 -1;13353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01935 P002.0921;04529 P002.0922;06147 P002.0923;06310 P002.0924;08772 P002.0925;06329 P002.092\
    6;08784 P002.0927;09140 P002.0928;12075 P002.0929;12311 P002.0930;12370 P002.0931;12544 P003.0\
    963;12644 P002.0933;12583 P002.0934;12729 P002.0935;12994 P002.0936;13353 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-25413) 262144, degreeTerms% "01923 1;01930 -1;0\
    4806 -1;07127 -1;06147 -1;08772 -1;07184 -1;11973 -1;08784 -1;12075 -1;07237 -1;09853 -1;1237\
    0 -1;12644 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01930 P002.0921;04806 P002.0938;06147 P002.0923;07127 P002.0939;08772 P002.0925;07184 P002.094\
    0;08784 P002.0927;11973 P002.0941;12075 P002.0929;07237 P002.0942;12370 P002.0931;09853 P002.0\
    943;12644 P002.0933;09975 P002.0944;12729 P002.0935;13085 P002.0945;13353 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5659371) 16777216, degreeTerms% "01923 1;01925 \
    -1;05202 -1;08587 -1;06329 -1;09140 -1;07184 -1;11973 -1;08784 -1;12075 -1;09594 -1;12776 -1;1\
    2583 -1;12994 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01925 P002.0921;05202 P002.0956;06329 P002.0926;07184 P002.0940;08784 P002.0927;08587 P002.094\
    8;09140 P002.0928;11973 P002.0941;12075 P002.0929;09594 P002.0952;12583 P002.0934;09975 P002.0\
    944;12729 P002.0935;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01923 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-114285) 2097152, degreeTerms% "01923 1;0192\
    4 -1;05984 -1;09533 -1;12311 -1;12544 -1;07237 -1;09853 -1;12370 -1;12644 -1;09594 -1;1277\
    6 -1;12583 -1;12994 -1;09975 -1;13085 -1;12729 -1;13353 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01924 P002.0921;05984 P002.0951;12311 P002.0930;07237 P002.0942;12370 P002.0931;09533 P003.096\
    0;12544 P003.0963;09853 P002.0943;12644 P002.0933;09594 P002.0952;12583 P002.0934;09975 P002.0\
    944;12729 P002.0935;12776 P002.0950;12994 P002.0936;13085 P002.0945;13353 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4061483) 67108864, degreeTerms% "05094 1;05\
    100 -1;16286 -1;16939 -1;17037 -1;18518 -1;18131 -1;18870 -1;21962 -1;22584 -1;18222 -1;22\
    188 -1;19061 -1;22763 -1;25675 -1;25882 -1;26036 -1;26792 -1;24154 -1;24222 -1;24718 -1;26\
    439 -1;26509 -1;26619 -1;28115 -1;28239 -1;27427 -1;28295 -1;27735 -1;28416 -1;28516 -1;28\
    637 -1;28758 -1;28902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05100 R002.0854;16286 R002.0855;16939 R002.0856;17037 R002.0857;18518 R002.0858;18131 R002.085\
    9;18870 R002.0860;21962 R002.0861;22584 R002.0862;18222 R002.0863;22188 R002.0864;19061 R002.0\
    865;22763 R002.0866;25675 R002.0867;25882 R002.0868;26036 R002.0869;26792 R002.0870;24154 R002\
    .0871;24222 R002.0872;24718 R002.0873;26439 R002.0874;26509 R002.0875;26619 R002.0876;28115 R0\
    02.0877;28239 R002.0878;27427 R002.0879;28295 R002.0880;27735 R002.0881;28416 R002.0882;28516 \
    R002.0883;28637 R002.0884;28758 R002.0885;28902 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3587729) 67108864, degreeTerms% "05094 1;0\
    5099 -1;16423 -1;16939 -1;18391 -1;18518 -1;18448 -1;18870 -1;22527 -1;22584 -1;22055 -1;2\
    2188 -1;22684 -1;22763 -1;25845 -1;25882 -1;26726 -1;26792 -1;22163 -1;24222 -1;25756 -1;2\
    6439 -1;26081 -1;26619 -1;28173 -1;28239 -1;28264 -1;28295 -1;28350 -1;28416 -1;28571 -1;2\
    8637 -1;28824 -1;28902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05099 R002.0854;16423 R002.0887;16939 R002.0856;18391 R002.0888;18518 R002.0858;18448 R002.088\
    9;18870 R002.0860;22527 R002.0890;22584 R002.0862;22055 R002.0891;22188 R002.0864;22684 R002.0\
    892;22763 R002.0866;25845 R002.0893;25882 R002.0868;26726 R002.0894;26792 R002.0870;22163 R002\
    .0895;24222 R002.0872;25756 R002.0896;26439 R002.0874;26081 R002.0897;26619 R002.0876;28173 R0\
    02.0898;28239 R002.0878;28264 R002.0899;28295 R002.0880;28350 R002.0900;28416 R002.0882;28571 \
    R002.0901;28637 R002.0884;28824 R002.0902;28902 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2124767) 67108864, degreeTerms% "05094 1;05\
    098 -1;16700 -1;17037 -1;18391 -1;18518 -1;21826 -1;21962 -1;22527 -1;22584 -1;18943 -1;19\
    061 -1;22684 -1;22763 -1;25990 -1;26036 -1;26726 -1;26792 -1;24487 -1;24718 -1;25756 -1;26\
    439 -1;28081 -1;28115 -1;28173 -1;28239 -1;27472 -1;27735 -1;28350 -1;28416 -1;28692 -1;28\
    758 -1;28824 -1;28902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05098 R002.0854;16700 R002.0903;17037 R002.0857;18391 R002.0888;18518 R002.0858;21826 R002.090\
    4;21962 R002.0861;22527 R002.0890;22584 R002.0862;18943 R002.0905;19061 R002.0865;22684 R002.0\
    892;22763 R002.0866;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;24487 R002\
    .0907;24718 R002.0873;25756 R002.0896;26439 R002.0874;28081 R002.0908;28115 R002.0877;28173 R0\
    02.0898;28239 R002.0878;27472 R002.0909;27735 R002.0881;28350 R002.0900;28416 R002.0882;28692 \
    R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (554207) 33554432, degreeTerms% "05094 1;05097 -\
    1;17934 -1;18131 -1;18448 -1;18870 -1;21826 -1;21962 -1;22527 -1;22584 -1;25624 -1;25675 -1;25\
    845 -1;25882 -1;25990 -1;26036 -1;26726 -1;26792 -1;25967 -1;26509 -1;26081 -1;26619 -1;28081 \
    -1;28115 -1;28173 -1;28239 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28758 -1;28824 -1;2\
    8902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05097 R002.0854;17934 R002.0911;18131 R002.0859;18448 R002.0889;18870 R002.0860;21826 R002.090\
    4;21962 R002.0861;22527 R002.0890;22584 R002.0862;25624 R002.0912;25675 R002.0867;25845 R002.0\
    893;25882 R002.0868;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;25967 R002\
    .0913;26509 R002.0875;26081 R002.0897;26619 R002.0876;28081 R002.0908;28115 R002.0877;28173 R0\
    02.0898;28239 R002.0878;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 \
    R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-146529) 67108864, degreeTerms% "05094 1;05\
    096 -1;17994 -1;18222 -1;22055 -1;22188 -1;18943 -1;19061 -1;22684 -1;22763 -1;25624 -1;25\
    675 -1;25845 -1;25882 -1;25990 -1;26036 -1;26726 -1;26792 -1;27402 -1;27427 -1;28264 -1;28\
    295 -1;27472 -1;27735 -1;28350 -1;28416 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28\
    758 -1;28824 -1;28902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05096 R002.0854;17994 R002.0915;18222 R002.0863;22055 R002.0891;22188 R002.0864;18943 R002.090\
    5;19061 R002.0865;22684 R002.0892;22763 R002.0866;25624 R002.0912;25675 R002.0867;25845 R002.0\
    893;25882 R002.0868;25990 R002.0906;26036 R002.0869;26726 R002.0894;26792 R002.0870;27402 R002\
    .0922;27427 R002.0879;28264 R002.0899;28295 R002.0880;27472 R002.0909;27735 R002.0881;28350 R0\
    02.0900;28416 R002.0882;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 \
    R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05094 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (2917905) 67108864, degreeTerms% "05094 1;05\
    095 -1;21794 -1;24154 -1;22163 -1;24222 -1;24487 -1;24718 -1;25756 -1;26439 -1;25967 -1;26\
    509 -1;26081 -1;26619 -1;28081 -1;28115 -1;28173 -1;28239 -1;27402 -1;27427 -1;28264 -1;28\
    295 -1;27472 -1;27735 -1;28350 -1;28416 -1;28461 -1;28516 -1;28571 -1;28637 -1;28692 -1;28\
    758 -1;28824 -1;28902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05095 R002.0854;21794 R002.0917;24154 R002.0871;22163 R002.0895;24222 R002.0872;24487 R002.090\
    7;24718 R002.0873;25756 R002.0896;26439 R002.0874;25967 R002.0913;26509 R002.0875;26081 R002.0\
    897;26619 R002.0876;28081 R002.0908;28115 R002.0877;28173 R002.0898;28239 R002.0878;27402 R002\
    .0922;27427 R002.0879;28264 R002.0899;28295 R002.0880;27472 R002.0909;27735 R002.0881;28350 R0\
    02.0900;28416 R002.0882;28461 R002.0914;28516 R002.0883;28571 R002.0901;28637 R002.0884;28692 \
    R002.0910;28758 R002.0885;28824 R002.0902;28902 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1055513) 67108864, degreeTerms% "00101 1;0010\
    2 -1;00389 -1;00566 -1;00647 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00102 P001.0443;00389 P001.0483;00566 P001.0482;00647 P001.0479;00709 P001.0480"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04960


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5580175) 67108864, degreeTerms% "00101 1;00107 \
    -1;00320 -1;00566 -1;00563 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00107 P001.0443;00320 P001.0481;00563 P001.0478;00566 P001.0482;00709 P001.0480"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00101 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3247937) 33554432, degreeTerms% "00101 1;00104 \
    -1;00376 -1;00647 -1;00563 -1;00709 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00104 P001.0443;00376 P001.0477;00563 P001.0478;00647 P001.0479;00709 P001.0480"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-592803) 67108864, degreeTerms% "00309 1;00312 -\
    1;01131 -1;02598 -1;01473 -1;02852 -1;02056 -1;03114 -1;02299 -1;03360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00312 P001.0481;01131 P001.0535;01473 P001.0525;02056 P001.0532;02299 P001.0526;02598 P001.053\
    6;02852 P001.0570;03114 P001.0534;03360 P001.0530"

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
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1162841) 33554432, degreeTerms% "00309 1;00310 \
    -1;01988 -1;02598 -1;02453 -1;02852 -1;02590 -1;03114 -1;02844 -1;03360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00310 P001.0481;01988 P001.0537;02453 P003.0965;02590 P001.0573;02844 P001.0528;02598 P001.053\
    6;02852 P001.0570;03114 P001.0534;03360 P001.0530"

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
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (35671) 67108864, degreeTerms% "00309 1;00321 -1;\
    00897 -1;01473 -1;02453 -1;02852 -1;01469 -1;02299 -1;02844 -1;03360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00321 P001.0481;00897 P001.0566;01469 P001.0524;01473 P001.0525;02299 P001.0526;02453 P003.096\
    5;02844 P001.0528;02852 P001.0570;03360 P001.0530"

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
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00309 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-608321) 16777216, degreeTerms% "00309 1;00315 -\
    1;01127 -1;02056 -1;02590 -1;03114 -1;01469 -1;02299 -1;02844 -1;03360 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00315 P001.0481;01127 P001.0572;01469 P001.0524;02056 P001.0532;02299 P001.0526;02590 P001.057\
    3;02844 P001.0528;03114 P001.0534;03360 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (625787) 33554432, degreeTerms% "01978 1;0198\
    0 -1;05107 -1;06359 -1;07114 -1;08821 -1;08634 -1;09171 -1;11991 -1;12110 -1;09525 -1;1253\
    3 -1;09825 -1;12612 -1;12755 -1;13013 -1;13064 -1;13372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01980 P002.0921;05107 P002.0956;06359 P002.0926;07114 P002.0940;08821 P002.0927;08634 P002.094\
    8;09171 P002.0928;11991 P002.0941;12110 P002.0929;09525 P002.0952;12533 P002.0934;09825 P002.0\
    944;12612 P002.0935;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (67847) 33554432, degreeTerms% "01978 1;01988 -1;\
    04546 -1;06359 -1;06172 -1;08821 -1;06357 -1;09171 -1;08819 -1;12110 -1;12299 -1;12533 -1;1234\
    9 -1;12612 -1;12529 -1;13013 -1;12608 -1;13372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01988 P002.0921;04546 P002.0922;06172 P002.0923;06357 P002.0924;08819 P002.0925;06359 P002.092\
    6;08821 P002.0927;09171 P002.0928;12110 P002.0929;12299 P002.0955;12349 P002.0931;12529 P002.0\
    932;12608 P002.0933;12533 P002.0934;12612 P002.0935;13013 P002.0936;13372 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1119809) 67108864, degreeTerms% "01978 1;01984 -\
    1;04792 -1;07114 -1;06172 -1;08821 -1;07111 -1;11991 -1;08819 -1;12110 -1;07223 -1;09825 -1;12\
    349 -1;12612 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01984 P002.0921;04792 P002.0938;06172 P002.0923;07111 P002.0939;08819 P002.0925;07114 P002.094\
    0;08821 P002.0927;11991 P002.0941;12110 P002.0929;07223 P002.0942;12349 P002.0931;09821 P002.0\
    943;12608 P002.0933;09825 P002.0944;12612 P002.0935;13064 P002.0945;13372 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-8989699) 33554432, degreeTerms% "01978 1;01981 \
    -1;05104 -1;08634 -1;06357 -1;09171 -1;07111 -1;11991 -1;08819 -1;12110 -1;09521 -1;12755 -1;1\
    2529 -1;13013 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01981 P002.0921;05104 P002.0947;06357 P002.0924;07111 P002.0939;08819 P002.0925;08634 P002.094\
    8;09171 P002.0928;11991 P002.0941;12110 P002.0929;09521 P002.0949;12529 P002.0932;09821 P002.0\
    943;12608 P002.0933;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01978 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-235009) 33554432, degreeTerms% "01978 1;01979 \
    -1;06034 -1;09525 -1;12299 -1;12533 -1;07223 -1;09825 -1;12349 -1;12612 -1;09521 -1;12755 -1;1\
    2529 -1;13013 -1;09821 -1;13064 -1;12608 -1;13372 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01979 P002.0921;06034 P002.0951;12299 P002.0955;07223 P002.0942;12349 P002.0931;09521 P002.094\
    9;12529 P002.0932;09821 P002.0943;12608 P002.0933;09525 P002.0952;12533 P002.0934;09825 P002.0\
    944;12612 P002.0935;12755 P002.0950;13013 P002.0936;13064 P002.0945;13372 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-792597) 67108864, degreeTerms% "00373 1;00389 \
    -1;00932 -1;01509 -1;01584 -1;02334 -1;02468 -1;02892 -1;03003 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00389 P001.0481;00932 P001.0523;01509 P001.0524;01584 P001.0525;02334 P001.0526;02468 P001.052\
    7;02892 P001.0528;03003 P001.0529;03449 P001.0530"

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
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-410227) 67108864, degreeTerms% "00373 1;00379 \
    -1;01135 -1;01509 -1;02096 -1;02334 -1;02601 -1;02892 -1;03203 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00379 P001.0481;01135 P001.0531;01509 P001.0524;02096 P001.0532;02334 P001.0526;02601 P001.053\
    3;02892 P001.0528;03203 P001.0534;03449 P001.0530"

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
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (586423) 67108864, degreeTerms% "00373 1;00376 -\
    1;01208 -1;01584 -1;02096 -1;02334 -1;02739 -1;03003 -1;03203 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00376 P001.0481;01208 P001.0535;01584 P001.0525;02096 P001.0532;02334 P001.0526;02739 P001.053\
    6;03003 P001.0529;03203 P001.0534;03449 P001.0530"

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
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00373 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-101525) 67108864, degreeTerms% "00373 1;00374 \
    -1;01997 -1;02468 -1;02601 -1;02892 -1;02739 -1;03003 -1;03203 -1;03449 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00374 P001.0481;01997 P001.0537;02468 P001.0527;02601 P001.0533;02892 P001.0528;02739 P001.053\
    6;03003 P001.0529;03203 P001.0534;03449 P001.0530"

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
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-294157) 33554432, degreeTerms% "01121 1;01131 \
    -1;03988 -1;05529 -1;04260 -1;06448 -1;05243 -1;08366 -1;05889 -1;08944 -1;06076 -1;09648 -1;0\
    6418 -1;10235 -1;08664 -1;10644 -1;08922 -1;10878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01131 P002.0680;03988 P002.0681;04260 P002.0653;05243 P002.0669;05889 P002.0655;06076 P002.067\
    7;06418 P002.0657;08664 P002.0671;08922 P002.0659;05529 P002.0682;06448 P002.0661;08366 P002.0\
    673;08944 P002.0663;09648 P002.0679;10235 P002.0665;10644 P002.0675;10878 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04976


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-574765) 67108864, degreeTerms% "01121 1;01122 -\
    1;05106 -1;05529 -1;06097 -1;06448 -1;08248 -1;08366 -1;08686 -1;08944 -1;09522 -1;09648 -1;09\
    633 -1;10235 -1;10360 -1;10644 -1;10629 -1;10878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01122 P002.0680;05106 P002.0683;06097 R002.0853;05529 P002.0682;06448 P002.0661;08248 P002.067\
    2;08686 P002.0662;08366 P002.0673;08944 P002.0663;09522 P002.0678;09633 P002.0664;09648 P002.0\
    679;10235 P002.0665;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-286727) 67108864, degreeTerms% "01121 1;01136 -\
    1;03974 -1;04260 -1;06097 -1;06448 -1;05221 -1;05889 -1;08686 -1;08944 -1;05505 -1;06418 -1;09\
    633 -1;10235 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01136 P002.0680;03974 P005.1672;04260 P002.0653;05221 P002.0654;05889 P002.0655;05505 P002.065\
    6;06418 P002.0657;08351 P002.0658;08922 P002.0659;06097 R002.0853;06448 P002.0661;08686 P002.0\
    662;08944 P002.0663;09633 P002.0664;10235 P002.0665;10629 P002.0666;10878 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (714495) 67108864, degreeTerms% "01121 1;0112\
    7 -1;04910 -1;05243 -1;08248 -1;08366 -1;05221 -1;05889 -1;08686 -1;08944 -1;08235 -1;0866\
    4 -1;10360 -1;10644 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01127 P002.0680;04910 P002.0668;05221 P002.0654;05243 P002.0669;05889 P002.0655;08235 P002.067\
    0;08351 P002.0658;08664 P002.0671;08922 P002.0659;08248 P002.0672;08686 P002.0662;08366 P002.0\
    673;08944 P002.0663;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01121 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1842127) 67108864, degreeTerms% "01121 1;01124 \
    -1;05074 -1;06076 -1;09522 -1;09648 -1;05505 -1;06418 -1;09633 -1;10235 -1;08235 -1;08664 -1;1\
    0360 -1;10644 -1;08351 -1;08922 -1;10629 -1;10878 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01124 P002.0680;05074 P002.0676;05505 P002.0656;06076 P002.0677;06418 P002.0657;08235 P002.067\
    0;08351 P002.0658;08664 P002.0671;08922 P002.0659;09522 P002.0678;09633 P002.0664;09648 P002.0\
    679;10235 P002.0665;10360 P002.0674;10629 P002.0666;10644 P002.0675;10878 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3735181) 67108864, degreeTerms% "05101 1;05\
    107 -1;16287 -1;16940 -1;17036 -1;18520 -1;18132 -1;18871 -1;21963 -1;22586 -1;18221 -1;22\
    186 -1;19059 -1;22760 -1;25672 -1;25883 -1;26033 -1;26793 -1;24162 -1;24229 -1;24717 -1;26\
    448 -1;26531 -1;26641 -1;28116 -1;28240 -1;27424 -1;28294 -1;27732 -1;28417 -1;28517 -1;28\
    638 -1;28759 -1;28903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05107 R002.0854;16287 R002.0855;16940 R002.0856;17036 R002.0857;18520 R002.0858;18132 R002.085\
    9;18871 R002.0860;21963 R002.0861;22586 R002.0862;18221 R002.0863;22186 R002.0864;19059 R002.0\
    865;22760 R002.0866;25672 R002.0867;25883 R002.0868;26033 R002.0869;26793 R002.0870;24162 R002\
    .0871;24229 R002.0872;24717 R002.0873;26448 R002.0874;26531 R002.0875;26641 R002.0876;28116 R0\
    02.0877;28240 R002.0878;27424 R002.0879;28294 R002.0880;27732 R002.0881;28417 R002.0882;28517 \
    R002.0883;28638 R002.0884;28759 R002.0885;28903 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (18941) 2097152, degreeTerms% "05101 1;05106 \
    -1;16430 -1;16940 -1;18393 -1;18520 -1;18459 -1;18871 -1;22529 -1;22586 -1;22054 -1;22186 \
    -1;22682 -1;22760 -1;25846 -1;25883 -1;26727 -1;26793 -1;22177 -1;24229 -1;25766 -1;26448 \
    -1;26098 -1;26641 -1;28174 -1;28240 -1;28263 -1;28294 -1;28351 -1;28417 -1;28572 -1;28638 \
    -1;28825 -1;28903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05106 R002.0854;16430 R002.0887;16940 R002.0856;18393 R002.0888;18520 R002.0858;18459 R002.088\
    9;18871 R002.0860;22529 R002.0890;22586 R002.0862;22054 R002.0891;22186 R002.0864;22682 R002.0\
    892;22760 R002.0866;25846 R002.0893;25883 R002.0868;26727 R002.0894;26793 R002.0870;22177 R002\
    .0895;24229 R002.0872;25766 R002.0896;26448 R002.0874;26098 R002.0897;26641 R002.0876;28174 R0\
    02.0898;28240 R002.0878;28263 R002.0899;28294 R002.0880;28351 R002.0900;28417 R002.0882;28572 \
    R002.0901;28638 R002.0884;28825 R002.0902;28903 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (59663) 33554432, degreeTerms% "05101 1;0510\
    5 -1;16696 -1;17036 -1;18393 -1;18520 -1;21827 -1;21963 -1;22529 -1;22586 -1;18942 -1;1905\
    9 -1;22682 -1;22760 -1;25987 -1;26033 -1;26727 -1;26793 -1;24483 -1;24717 -1;25766 -1;2644\
    8 -1;28082 -1;28116 -1;28174 -1;28240 -1;27468 -1;27732 -1;28351 -1;28417 -1;28693 -1;2875\
    9 -1;28825 -1;28903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05105 R002.0854;16696 R002.0903;17036 R002.0857;18393 R002.0888;18520 R002.0858;21827 R002.090\
    4;21963 R002.0861;22529 R002.0890;22586 R002.0862;18942 R002.0905;19059 R002.0865;22682 R002.0\
    892;22760 R002.0866;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;24483 R002\
    .0907;24717 R002.0873;25766 R002.0896;26448 R002.0874;28082 R002.0908;28116 R002.0877;28174 R0\
    02.0898;28240 R002.0878;27468 R002.0909;27732 R002.0881;28351 R002.0900;28417 R002.0882;28693 \
    R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (285697) 33554432, degreeTerms% "05101 1;0510\
    4 -1;17931 -1;18132 -1;18459 -1;18871 -1;21827 -1;21963 -1;22529 -1;22586 -1;25625 -1;2567\
    2 -1;25846 -1;25883 -1;25987 -1;26033 -1;26727 -1;26793 -1;25979 -1;26531 -1;26098 -1;2664\
    1 -1;28082 -1;28116 -1;28174 -1;28240 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;2875\
    9 -1;28825 -1;28903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05104 R002.0854;17931 R002.0911;18132 R002.0859;18459 R002.0889;18871 R002.0860;21827 R002.090\
    4;21963 R002.0861;22529 R002.0890;22586 R002.0862;25625 R002.0912;25672 R002.0867;25846 R002.0\
    893;25883 R002.0868;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;25979 R002\
    .0913;26531 R002.0875;26098 R002.0897;26641 R002.0876;28082 R002.0908;28116 R002.0877;28174 R0\
    02.0898;28240 R002.0878;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 \
    R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-649747) 16777216, degreeTerms% "05101 1;05103 -\
    1;17997 -1;18221 -1;22054 -1;22186 -1;18942 -1;19059 -1;22682 -1;22760 -1;25625 -1;25672 -1;25\
    846 -1;25883 -1;25987 -1;26033 -1;26727 -1;26793 -1;27400 -1;27424 -1;28263 -1;28294 -1;27468 \
    -1;27732 -1;28351 -1;28417 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;28759 -1;28825 -1;2\
    8903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05103 R002.0854;17997 R002.0915;18221 R002.0863;22054 R002.0891;22186 R002.0864;18942 R002.090\
    5;19059 R002.0865;22682 R002.0892;22760 R002.0866;25625 R002.0912;25672 R002.0867;25846 R002.0\
    893;25883 R002.0868;25987 R002.0906;26033 R002.0869;26727 R002.0894;26793 R002.0870;27400 R002\
    .0922;27424 R002.0879;28263 R002.0899;28294 R002.0880;27468 R002.0909;27732 R002.0881;28351 R0\
    02.0900;28417 R002.0882;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 \
    R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05101 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2204285) 67108864, degreeTerms% "05101 1;05102 -\
    1;21798 -1;24162 -1;22177 -1;24229 -1;24483 -1;24717 -1;25766 -1;26448 -1;25979 -1;26531 -1;26\
    098 -1;26641 -1;28082 -1;28116 -1;28174 -1;28240 -1;27400 -1;27424 -1;28263 -1;28294 -1;27468 \
    -1;27732 -1;28351 -1;28417 -1;28462 -1;28517 -1;28572 -1;28638 -1;28693 -1;28759 -1;28825 -1;2\
    8903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05102 R002.0854;21798 R002.0921;24162 R002.0871;22177 R002.0895;24229 R002.0872;24483 R002.090\
    7;24717 R002.0873;25766 R002.0896;26448 R002.0874;25979 R002.0913;26531 R002.0875;26098 R002.0\
    897;26641 R002.0876;28082 R002.0908;28116 R002.0877;28174 R002.0898;28240 R002.0878;27400 R002\
    .0922;27424 R002.0879;28263 R002.0899;28294 R002.0880;27468 R002.0909;27732 R002.0881;28351 R0\
    02.0900;28417 R002.0882;28462 R002.0914;28517 R002.0883;28572 R002.0901;28638 R002.0884;28693 \
    R002.0910;28759 R002.0885;28825 R002.0902;28903 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-447331) 16777216, degreeTerms% "00075 1;00079 \
    -1;00292 -1;00601 -1;00531 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00079 P001.0443;00292 P001.0477;00531 P001.0604;00601 P001.0479;00684 P001.0602"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1270765) 67108864, degreeTerms% "00075 1;0007\
    6 -1;00462 -1;00601 -1;00588 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0443;00462 P001.0483;00588 P001.0482;00601 P001.0479;00684 P001.0602"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2633757) 67108864, degreeTerms% "00075 1;0008\
    5 -1;00282 -1;00531 -1;00588 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00085 P001.0443;00282 P001.0481;00531 P001.0604;00588 P001.0482;00684 P001.0602"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2680729) 67108864, degreeTerms% "00451 1;0045\
    4 -1;01179 -1;02735 -1;01668 -1;03067 -1;02209 -1;03266 -1;02395 -1;03512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00454 P001.0481;01179 P001.0580;01668 P001.0525;02209 P001.0532;02395 P001.0526;02735 P001.058\
    1;03067 P001.0570;03266 P001.0534;03512 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1742777) 33554432, degreeTerms% "00451 1;0045\
    2 -1;02025 -1;02735 -1;02497 -1;03067 -1;02724 -1;03266 -1;03059 -1;03512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00452 P001.0481;02025 P001.0537;02497 P003.0965;02724 P001.0533;03059 P001.0528;02735 P001.058\
    1;03067 P001.0570;03266 P001.0534;03512 P001.0530"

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
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-136277) 16777216, degreeTerms% "00451 1;00463 \
    -1;00990 -1;01668 -1;02497 -1;03067 -1;01664 -1;02395 -1;03059 -1;03512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00463 P001.0481;00990 P001.0566;01664 P001.0524;01668 P001.0525;02395 P001.0526;02497 P003.096\
    5;03059 P001.0528;03067 P001.0570;03512 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows04976
end
end
end

/- ENReplay.Batches.Degree.B0078 -/
section
/- ENReplay.Batches.Degree.B0078 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows04992


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00451 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-544689) 33554432, degreeTerms% "00451 1;00457 -\
    1;01170 -1;02209 -1;02724 -1;03266 -1;01664 -1;02395 -1;03059 -1;03512 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00457 P001.0481;01170 P001.0531;01664 P001.0524;02209 P001.0532;02395 P001.0526;02724 P001.053\
    3;03059 P001.0528;03266 P001.0534;03512 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-938701) 67108864, degreeTerms% "02015 1;02017 -\
    1;05114 -1;06366 -1;07194 -1;08905 -1;08600 -1;09145 -1;12010 -1;12134 -1;09580 -1;12572 -1;10\
    014 -1;12740 -1;12828 -1;13026 -1;13137 -1;13385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02017 P002.0921;05114 P002.0956;06366 P002.0926;07194 P002.0940;08905 P002.0927;08600 P002.094\
    8;09145 P002.0928;12010 P002.0941;12134 P002.0929;09580 P003.0962;12572 P003.0964;10014 P002.0\
    944;12740 P002.0935;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-133437) 16777216, degreeTerms% "02015 1;02025 -\
    1;04557 -1;06366 -1;06204 -1;08905 -1;06364 -1;09145 -1;08903 -1;12134 -1;12328 -1;12572 -1;12\
    408 -1;12740 -1;12567 -1;13026 -1;12736 -1;13385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02025 P002.0921;04557 P002.0922;06204 P002.0923;06364 P002.0924;08903 P002.0925;06366 P002.092\
    6;08905 P002.0927;09145 P002.0928;12134 P002.0929;12328 P002.0955;12408 P002.0931;12567 P003.0\
    963;12736 P002.0933;12572 P003.0964;12740 P002.0935;13026 P002.0936;13385 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-744351) 67108864, degreeTerms% "02015 1;02021 -\
    1;04849 -1;07194 -1;06204 -1;08905 -1;07191 -1;12010 -1;08903 -1;12134 -1;07294 -1;10014 -1;12\
    408 -1;12740 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02021 P002.0921;04849 P002.0938;06204 P002.0923;07191 P002.0939;08903 P002.0925;07194 P002.094\
    0;08905 P002.0927;12010 P002.0941;12134 P002.0929;07294 P002.0942;12408 P002.0931;10010 P002.0\
    943;12736 P002.0933;10014 P002.0944;12740 P002.0935;13137 P002.0959;13385 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (65817) 33554432, degreeTerms% "02015 1;02018 -1;\
    05111 -1;08600 -1;06364 -1;09145 -1;07191 -1;12010 -1;08903 -1;12134 -1;09575 -1;12828 -1;1256\
    7 -1;13026 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02018 P002.0921;05111 P002.0947;06364 P002.0924;07191 P002.0939;08903 P002.0925;08600 P002.094\
    8;09145 P002.0928;12010 P002.0941;12134 P002.0929;09575 P003.0960;12567 P003.0963;10010 P002.0\
    943;12736 P002.0933;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02015 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2467) 524288, degreeTerms% "02015 1;02016 -1;06\
    066 -1;09580 -1;12328 -1;12572 -1;07294 -1;10014 -1;12408 -1;12740 -1;09575 -1;12828 -1;12567 \
    -1;13026 -1;10010 -1;13137 -1;12736 -1;13385 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02016 P002.0921;06066 P002.0951;12328 P002.0955;07294 P002.0942;12408 P002.0931;09575 P003.096\
    0;12567 P003.0963;10010 P002.0943;12736 P002.0933;09580 P003.0962;12572 P003.0964;10014 P002.0\
    944;12740 P002.0935;12828 P003.0961;13026 P002.0936;13137 P002.0959;13385 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-441875) 16777216, degreeTerms% "00273 1;00292 -\
    1;00880 -1;01530 -1;01449 -1;02279 -1;02421 -1;02930 -1;02786 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00292 P001.0481;00880 P001.0523;01449 P002.0684;01530 P001.0525;02279 P002.0685;02421 P001.052\
    7;02786 P001.0528;02930 P001.0529;03338 P001.0530"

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
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-880619) 67108864, degreeTerms% "00273 1;00276 -\
    1;01172 -1;01530 -1;02034 -1;02279 -1;02727 -1;02930 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00276 P001.0481;01172 P001.0535;01530 P001.0525;02034 P001.0532;02279 P002.0685;02727 P001.053\
    6;02930 P001.0529;03092 P001.0534;03338 P001.0530"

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
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (297797) 16777216, degreeTerms% "00273 1;0028\
    2 -1;01111 -1;01449 -1;02034 -1;02279 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00282 P001.0481;01111 P001.0572;01449 P002.0684;02034 P001.0532;02279 P002.0685;02553 P001.057\
    3;02786 P001.0528;03092 P001.0534;03338 P001.0530"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00273 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (301697) 67108864, degreeTerms% "00273 1;0027\
    4 -1;01957 -1;02421 -1;02727 -1;02930 -1;02553 -1;02786 -1;03092 -1;03338 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00274 P001.0481;01957 P001.0537;02421 P001.0527;02553 P001.0573;02786 P001.0528;02727 P001.053\
    6;02930 P001.0529;03092 P001.0534;03338 P001.0530"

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
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-652027) 67108864, degreeTerms% "01165 1;01179 \
    -1;04000 -1;05585 -1;04274 -1;06511 -1;05264 -1;08394 -1;05907 -1;08972 -1;06190 -1;09669 -1;0\
    6635 -1;10250 -1;08839 -1;10658 -1;09049 -1;10893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01179 P002.0680;04000 P002.0652;04274 P002.0653;05264 P002.0654;05907 P002.0655;05585 P002.065\
    6;06511 P002.0657;08394 P002.0658;08972 P002.0659;06190 P002.0660;06635 P002.0661;08839 P002.0\
    662;09049 P002.0663;09669 P002.0686;10250 P002.0687;10658 P002.0666;10893 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (25641) 8388608, degreeTerms% "01165 1;01167 -1;\
    05113 -1;05585 -1;06109 -1;06511 -1;08231 -1;08394 -1;08714 -1;08972 -1;09577 -1;09669 -1;0973\
    4 -1;10250 -1;10375 -1;10658 -1;10706 -1;10893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01167 P002.0680;05113 P002.0676;05585 P002.0656;06109 R002.0918;06511 P002.0657;08231 P002.068\
    9;08394 P002.0658;08714 P002.0671;08972 P002.0659;09577 P002.0678;09669 P002.0686;09734 P002.0\
    679;10250 P002.0687;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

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
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-57911) 16777216, degreeTerms% "01165 1;01174 -\
    1;04051 -1;04274 -1;06109 -1;06511 -1;05368 -1;05907 -1;08714 -1;08972 -1;05666 -1;06635 -1;09\
    734 -1;10250 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01174 P002.0680;04051 R002.0919;04274 P002.0653;05368 P002.0669;05907 P002.0655;06109 R002.091\
    8;06511 P002.0657;08714 P002.0671;08972 P002.0659;05666 P002.0682;06635 P002.0661;08439 P002.0\
    673;09049 P002.0663;09734 P002.0679;10250 P002.0687;10706 P002.0675;10893 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-203983) 16777216, degreeTerms% "01165 1;01170 \
    -1;04906 -1;05264 -1;08231 -1;08394 -1;05368 -1;05907 -1;08714 -1;08972 -1;08297 -1;08839 -1;1\
    0375 -1;10658 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01170 P002.0680;04906 P002.0688;05264 P002.0654;05368 P002.0669;05907 P002.0655;08231 P002.068\
    9;08394 P002.0658;08714 P002.0671;08972 P002.0659;08297 P002.0672;08839 P002.0662;08439 P002.0\
    673;09049 P002.0663;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01165 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (64395) 8388608, degreeTerms% "01165 1;01166 -1;\
    05207 -1;06190 -1;09577 -1;09669 -1;05666 -1;06635 -1;09734 -1;10250 -1;08297 -1;08839 -1;1037\
    5 -1;10658 -1;08439 -1;09049 -1;10706 -1;10893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01166 P002.0680;05207 P002.0683;06190 P002.0660;05666 P002.0682;06635 P002.0661;08297 P002.067\
    2;08839 P002.0662;08439 P002.0673;09049 P002.0663;09577 P002.0678;09669 P002.0686;09734 P002.0\
    679;10250 P002.0687;10375 P002.0674;10658 P002.0666;10706 P002.0675;10893 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (68625) 16777216, degreeTerms% "05108 1;0511\
    4 -1;16288 -1;16941 -1;17038 -1;18529 -1;18119 -1;18859 -1;21965 -1;22588 -1;18231 -1;2219\
    8 -1;19070 -1;22773 -1;25677 -1;25884 -1;26037 -1;26794 -1;24169 -1;24231 -1;24735 -1;2645\
    0 -1;26521 -1;26631 -1;28117 -1;28241 -1;27428 -1;28296 -1;27736 -1;28418 -1;28518 -1;2863\
    9 -1;28760 -1;28904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05114 R002.0854;16288 R002.0855;16941 R002.0856;17038 R002.0857;18529 R002.0858;18119 R002.085\
    9;18859 R002.0860;21965 R002.0861;22588 R002.0862;18231 R002.0863;22198 R002.0864;19070 R002.0\
    865;22773 R002.0866;25677 R002.0867;25884 R002.0868;26037 R002.0869;26794 R002.0870;24169 R002\
    .0871;24231 R002.0923;24735 R002.0873;26450 R002.0924;26521 R002.0875;26631 R002.0876;28117 R0\
    02.0877;28241 R002.0878;27428 R002.0925;28296 R002.0880;27736 R002.0926;28418 R002.0882;28518 \
    R002.0883;28639 R002.0884;28760 R002.0885;28904 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05008


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-917033) 67108864, degreeTerms% "05108 1;05113 -\
    1;16431 -1;16941 -1;18394 -1;18529 -1;18452 -1;18859 -1;22531 -1;22588 -1;22057 -1;22198 -1;22\
    685 -1;22773 -1;25838 -1;25884 -1;26728 -1;26794 -1;22178 -1;24231 -1;25773 -1;26450 -1;26085 \
    -1;26631 -1;28175 -1;28241 -1;28265 -1;28296 -1;28352 -1;28418 -1;28573 -1;28639 -1;28826 -1;2\
    8904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05113 R002.0854;16431 R002.0887;16941 R002.0856;18394 R002.0888;18529 R002.0858;18452 R002.088\
    9;18859 R002.0860;22531 R002.0890;22588 R002.0862;22057 R002.0891;22198 R002.0864;22685 R002.0\
    892;22773 R002.0866;25838 R002.0920;25884 R002.0868;26728 R002.0894;26794 R002.0870;22178 R002\
    .0895;24231 R002.0923;25773 R002.0896;26450 R002.0924;26085 R002.0897;26631 R002.0876;28175 R0\
    02.0898;28241 R002.0878;28265 R002.0899;28296 R002.0880;28352 R002.0900;28418 R002.0882;28573 \
    R002.0901;28639 R002.0884;28826 R002.0902;28904 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (4393) 8388608, degreeTerms% "05108 1;05112 -1;16\
    716 -1;17038 -1;18394 -1;18529 -1;21830 -1;21965 -1;22531 -1;22588 -1;18944 -1;19070 -1;22685 \
    -1;22773 -1;25991 -1;26037 -1;26728 -1;26794 -1;24510 -1;24735 -1;25773 -1;26450 -1;28083 -1;2\
    8117 -1;28175 -1;28241 -1;27500 -1;27736 -1;28352 -1;28418 -1;28694 -1;28760 -1;28826 -1;2890\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05112 R002.0854;16716 R002.0903;17038 R002.0857;18394 R002.0888;18529 R002.0858;21830 R002.090\
    4;21965 R002.0861;22531 R002.0890;22588 R002.0862;18944 R002.0905;19070 R002.0865;22685 R002.0\
    892;22773 R002.0866;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;24510 R002\
    .0907;24735 R002.0873;25773 R002.0896;26450 R002.0924;28083 R002.0908;28117 R002.0877;28175 R0\
    02.0898;28241 R002.0878;27500 R002.0909;27736 R002.0926;28352 R002.0900;28418 R002.0882;28694 \
    R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-158469) 33554432, degreeTerms% "05108 1;05111 -\
    1;17924 -1;18119 -1;18452 -1;18859 -1;21830 -1;21965 -1;22531 -1;22588 -1;25620 -1;25677 -1;25\
    838 -1;25884 -1;25991 -1;26037 -1;26728 -1;26794 -1;25969 -1;26521 -1;26085 -1;26631 -1;28083 \
    -1;28117 -1;28175 -1;28241 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;28760 -1;28826 -1;2\
    8904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05111 R002.0854;17924 R002.0911;18119 R002.0859;18452 R002.0889;18859 R002.0860;21830 R002.090\
    4;21965 R002.0861;22531 R002.0890;22588 R002.0862;25620 R002.0927;25677 R002.0867;25838 R002.0\
    920;25884 R002.0868;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;25969 R002\
    .0913;26521 R002.0875;26085 R002.0897;26631 R002.0876;28083 R002.0908;28117 R002.0877;28175 R0\
    02.0898;28241 R002.0878;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 \
    R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (281759) 67108864, degreeTerms% "05108 1;0511\
    0 -1;17998 -1;18231 -1;22057 -1;22198 -1;18944 -1;19070 -1;22685 -1;22773 -1;25620 -1;2567\
    7 -1;25838 -1;25884 -1;25991 -1;26037 -1;26728 -1;26794 -1;27410 -1;27428 -1;28265 -1;2829\
    6 -1;27500 -1;27736 -1;28352 -1;28418 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;2876\
    0 -1;28826 -1;28904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05110 R002.0854;17998 R002.0915;18231 R002.0863;22057 R002.0891;22198 R002.0864;18944 R002.090\
    5;19070 R002.0865;22685 R002.0892;22773 R002.0866;25620 R002.0927;25677 R002.0867;25838 R002.0\
    920;25884 R002.0868;25991 R002.0906;26037 R002.0869;26728 R002.0894;26794 R002.0870;27410 R002\
    .0916;27428 R002.0925;28265 R002.0899;28296 R002.0880;27500 R002.0909;27736 R002.0926;28352 R0\
    02.0900;28418 R002.0882;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 \
    R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05108 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (3977) 2097152, degreeTerms% "05108 1;05109 -1;21\
    799 -1;24169 -1;22178 -1;24231 -1;24510 -1;24735 -1;25773 -1;26450 -1;25969 -1;26521 -1;26085 \
    -1;26631 -1;28083 -1;28117 -1;28175 -1;28241 -1;27410 -1;27428 -1;28265 -1;28296 -1;27500 -1;2\
    7736 -1;28352 -1;28418 -1;28463 -1;28518 -1;28573 -1;28639 -1;28694 -1;28760 -1;28826 -1;2890\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05109 R002.0854;21799 R002.0917;24169 R002.0871;22178 R002.0895;24231 R002.0923;24510 R002.090\
    7;24735 R002.0873;25773 R002.0896;26450 R002.0924;25969 R002.0913;26521 R002.0875;26085 R002.0\
    897;26631 R002.0876;28083 R002.0908;28117 R002.0877;28175 R002.0898;28241 R002.0878;27410 R002\
    .0916;27428 R002.0925;28265 R002.0899;28296 R002.0880;27500 R002.0909;27736 R002.0926;28352 R0\
    02.0900;28418 R002.0882;28463 R002.0914;28518 R002.0883;28573 R002.0901;28639 R002.0884;28694 \
    R002.0910;28760 R002.0885;28826 R002.0902;28904 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1309631) 67108864, degreeTerms% "00332 1;00351 \
    -1;00910 -1;01567 -1;01486 -1;02311 -1;02437 -1;02949 -1;02820 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00351 P001.0481;00910 P001.0523;01486 P002.0684;01567 P001.0525;02311 P002.0685;02437 P001.052\
    7;02820 P001.0528;02949 P001.0529;03375 P001.0530"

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
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4125309) 33554432, degreeTerms% "00332 1;00335 \
    -1;01193 -1;01567 -1;02071 -1;02311 -1;02651 -1;02949 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00335 P001.0481;01193 P001.0535;01567 P001.0525;02071 P001.0532;02311 P002.0685;02651 P001.053\
    6;02949 P001.0529;03129 P001.0534;03375 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-778217) 33554432, degreeTerms% "00332 1;00341 -\
    1;01147 -1;01486 -1;02071 -1;02311 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00341 P001.0481;01147 P001.0572;01486 P002.0684;02071 P001.0532;02311 P002.0685;02566 P001.057\
    3;02820 P001.0528;03129 P001.0534;03375 P001.0530"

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
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00332 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-150943) 4194304, degreeTerms% "00332 1;0033\
    3 -1;01867 -1;02437 -1;02651 -1;02949 -1;02566 -1;02820 -1;03129 -1;03375 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00333 P001.0481;01867 P001.0537;02437 P001.0527;02566 P001.0573;02820 P001.0528;02651 P001.053\
    6;02949 P001.0529;03129 P001.0534;03375 P001.0530"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-451621) 67108864, degreeTerms% "01186 1;01200 -\
    1;04007 -1;05592 -1;04287 -1;06518 -1;05278 -1;08400 -1;05920 -1;08978 -1;06176 -1;09675 -1;06\
    621 -1;10256 -1;08846 -1;10665 -1;09056 -1;10900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01200 P002.0680;04007 P002.0652;04287 P002.0653;05278 P002.0654;05920 P002.0655;05592 P002.065\
    6;06518 P002.0657;08400 P002.0658;08978 P002.0659;06176 P002.0660;06621 P002.0661;08846 P002.0\
    662;09056 P002.0663;09675 P002.0664;10256 P002.0665;10665 P002.0666;10900 P002.0667"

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
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3074907) 67108864, degreeTerms% "01186 1;0\
    1188 -1;05120 -1;05592 -1;06115 -1;06518 -1;08243 -1;08400 -1;08721 -1;08978 -1;09544 -1;0\
    9675 -1;09715 -1;10256 -1;10382 -1;10665 -1;10713 -1;10900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01188 P002.0680;05120 P002.0676;05592 P002.0656;06115 R002.0918;06518 P002.0657;08243 P002.068\
    9;08400 P002.0658;08721 P002.0671;08978 P002.0659;09544 P002.0678;09675 P002.0664;09715 P002.0\
    679;10256 P002.0665;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3491057) 67108864, degreeTerms% "01186 1;0\
    1195 -1;04057 -1;04287 -1;06115 -1;06518 -1;05375 -1;05920 -1;08721 -1;08978 -1;05652 -1;0\
    6621 -1;09715 -1;10256 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01195 P002.0680;04057 R002.0919;04287 P002.0653;05375 P002.0669;05920 P002.0655;06115 R002.091\
    8;06518 P002.0657;08721 P002.0671;08978 P002.0659;05652 P002.0682;06621 P002.0661;08446 P002.0\
    673;09056 P002.0663;09715 P002.0679;10256 P002.0665;10713 P002.0675;10900 P002.0667"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1062451) 33554432, degreeTerms% "01186 1;01191 \
    -1;04917 -1;05278 -1;08243 -1;08400 -1;05375 -1;05920 -1;08721 -1;08978 -1;08302 -1;08846 -1;1\
    0382 -1;10665 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01191 P002.0680;04917 P002.0688;05278 P002.0654;05375 P002.0669;05920 P002.0655;08243 P002.068\
    9;08400 P002.0658;08721 P002.0671;08978 P002.0659;08302 P002.0672;08846 P002.0662;08446 P002.0\
    673;09056 P002.0663;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01186 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1627965) 67108864, degreeTerms% "01186 1;01187 \
    -1;05186 -1;06176 -1;09544 -1;09675 -1;05652 -1;06621 -1;09715 -1;10256 -1;08302 -1;08846 -1;1\
    0382 -1;10665 -1;08446 -1;09056 -1;10713 -1;10900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01187 P002.0680;05186 P002.0683;06176 P002.0660;05652 P002.0682;06621 P002.0661;08302 P002.067\
    2;08846 P002.0662;08446 P002.0673;09056 P002.0663;09544 P002.0678;09675 P002.0664;09715 P002.0\
    679;10256 P002.0665;10382 P002.0674;10665 P002.0666;10713 P002.0675;10900 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2379259) 33554432, degreeTerms% "05115 1;0\
    5121 -1;16289 -1;16943 -1;17040 -1;18530 -1;18122 -1;18861 -1;21967 -1;22589 -1;18232 -1;2\
    2199 -1;19071 -1;22774 -1;25678 -1;25885 -1;26038 -1;26795 -1;24166 -1;24232 -1;24729 -1;2\
    6451 -1;26523 -1;26633 -1;28118 -1;28242 -1;27429 -1;28297 -1;27737 -1;28419 -1;28519 -1;2\
    8640 -1;28761 -1;28905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05121 R002.0854;16289 R002.0855;16943 R002.0856;17040 R002.0857;18530 R002.0858;18122 R002.085\
    9;18861 R002.0860;21967 R002.0861;22589 R002.0862;18232 R002.0863;22199 R002.0864;19071 R002.0\
    865;22774 R002.0866;25678 R002.0867;25885 R002.0868;26038 R002.0869;26795 R002.0870;24166 R002\
    .0871;24232 R002.0872;24729 R002.0873;26451 R002.0874;26523 R002.0875;26633 R002.0876;28118 R0\
    02.0877;28242 R002.0878;27429 R002.0879;28297 R002.0880;27737 R002.0881;28419 R002.0882;28519 \
    R002.0883;28640 R002.0884;28761 R002.0885;28905 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3828347) 67108864, degreeTerms% "05115 1;0\
    5120 -1;16432 -1;16943 -1;18395 -1;18530 -1;18454 -1;18861 -1;22532 -1;22589 -1;22058 -1;2\
    2199 -1;22686 -1;22774 -1;25840 -1;25885 -1;26729 -1;26795 -1;22169 -1;24232 -1;25769 -1;2\
    6451 -1;26086 -1;26633 -1;28176 -1;28242 -1;28266 -1;28297 -1;28353 -1;28419 -1;28574 -1;2\
    8640 -1;28827 -1;28905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05120 R002.0854;16432 R002.0887;16943 R002.0856;18395 R002.0888;18530 R002.0858;18454 R002.088\
    9;18861 R002.0860;22532 R002.0890;22589 R002.0862;22058 R002.0891;22199 R002.0864;22686 R002.0\
    892;22774 R002.0866;25840 R002.0920;25885 R002.0868;26729 R002.0894;26795 R002.0870;22169 R002\
    .0895;24232 R002.0872;25769 R002.0896;26451 R002.0874;26086 R002.0897;26633 R002.0876;28176 R0\
    02.0898;28242 R002.0878;28266 R002.0899;28297 R002.0880;28353 R002.0900;28419 R002.0882;28574 \
    R002.0901;28640 R002.0884;28827 R002.0902;28905 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05024


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-359245) 33554432, degreeTerms% "05115 1;05119 -\
    1;16717 -1;17040 -1;18395 -1;18530 -1;21831 -1;21967 -1;22532 -1;22589 -1;18945 -1;19071 -1;22\
    686 -1;22774 -1;25992 -1;26038 -1;26729 -1;26795 -1;24507 -1;24729 -1;25769 -1;26451 -1;28084 \
    -1;28118 -1;28176 -1;28242 -1;27496 -1;27737 -1;28353 -1;28419 -1;28695 -1;28761 -1;28827 -1;2\
    8905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05119 R002.0854;16717 R002.0903;17040 R002.0857;18395 R002.0888;18530 R002.0858;21831 R002.090\
    4;21967 R002.0861;22532 R002.0890;22589 R002.0862;18945 R002.0905;19071 R002.0865;22686 R002.0\
    892;22774 R002.0866;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;24507 R002\
    .0907;24729 R002.0873;25769 R002.0896;26451 R002.0874;28084 R002.0908;28118 R002.0877;28176 R0\
    02.0898;28242 R002.0878;27496 R002.0909;27737 R002.0881;28353 R002.0900;28419 R002.0882;28695 \
    R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (82885) 4194304, degreeTerms% "05115 1;05118 \
    -1;17926 -1;18122 -1;18454 -1;18861 -1;21831 -1;21967 -1;22532 -1;22589 -1;25622 -1;25678 \
    -1;25840 -1;25885 -1;25992 -1;26038 -1;26729 -1;26795 -1;25970 -1;26523 -1;26086 -1;26633 \
    -1;28084 -1;28118 -1;28176 -1;28242 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28761 \
    -1;28827 -1;28905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05118 R002.0854;17926 R002.0911;18122 R002.0859;18454 R002.0889;18861 R002.0860;21831 R002.090\
    4;21967 R002.0861;22532 R002.0890;22589 R002.0862;25622 R002.0927;25678 R002.0867;25840 R002.0\
    920;25885 R002.0868;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;25970 R002\
    .0913;26523 R002.0875;26086 R002.0897;26633 R002.0876;28084 R002.0908;28118 R002.0877;28176 R0\
    02.0898;28242 R002.0878;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 \
    R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3244191) 67108864, degreeTerms% "05115 1;05\
    117 -1;17999 -1;18232 -1;22058 -1;22199 -1;18945 -1;19071 -1;22686 -1;22774 -1;25622 -1;25\
    678 -1;25840 -1;25885 -1;25992 -1;26038 -1;26729 -1;26795 -1;27404 -1;27429 -1;28266 -1;28\
    297 -1;27496 -1;27737 -1;28353 -1;28419 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28\
    761 -1;28827 -1;28905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05117 R002.0854;17999 R002.0915;18232 R002.0863;22058 R002.0891;22199 R002.0864;18945 R002.090\
    5;19071 R002.0865;22686 R002.0892;22774 R002.0866;25622 R002.0927;25678 R002.0867;25840 R002.0\
    920;25885 R002.0868;25992 R002.0906;26038 R002.0869;26729 R002.0894;26795 R002.0870;27404 R002\
    .0916;27429 R002.0879;28266 R002.0899;28297 R002.0880;27496 R002.0909;27737 R002.0881;28353 R0\
    02.0900;28419 R002.0882;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 \
    R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05115 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3436777) 67108864, degreeTerms% "05115 1;05\
    116 -1;21791 -1;24166 -1;22169 -1;24232 -1;24507 -1;24729 -1;25769 -1;26451 -1;25970 -1;26\
    523 -1;26086 -1;26633 -1;28084 -1;28118 -1;28176 -1;28242 -1;27404 -1;27429 -1;28266 -1;28\
    297 -1;27496 -1;27737 -1;28353 -1;28419 -1;28464 -1;28519 -1;28574 -1;28640 -1;28695 -1;28\
    761 -1;28827 -1;28905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05116 R002.0854;21791 R002.0921;24166 R002.0871;22169 R002.0895;24232 R002.0872;24507 R002.090\
    7;24729 R002.0873;25769 R002.0896;26451 R002.0874;25970 R002.0913;26523 R002.0875;26086 R002.0\
    897;26633 R002.0876;28084 R002.0908;28118 R002.0877;28176 R002.0898;28242 R002.0878;27404 R002\
    .0916;27429 R002.0879;28266 R002.0899;28297 R002.0880;27496 R002.0909;27737 R002.0881;28353 R0\
    02.0900;28419 R002.0882;28464 R002.0914;28519 R002.0883;28574 R002.0901;28640 R002.0884;28695 \
    R002.0910;28761 R002.0885;28827 R002.0902;28905 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-535595) 16777216, degreeTerms% "00427 1;00430 -\
    1;01234 -1;02687 -1;01647 -1;02991 -1;02172 -1;03250 -1;02379 -1;03496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00430 P001.0481;01234 P001.0580;01647 P001.0525;02172 P001.0532;02379 P001.0526;02687 P001.053\
    6;02991 P001.0570;03250 P001.0534;03496 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3449715) 67108864, degreeTerms% "00427 1;00428 \
    -1;01898 -1;02687 -1;02486 -1;02991 -1;02679 -1;03250 -1;02983 -1;03496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00428 P001.0481;01898 P001.0537;02486 P001.0577;02679 P001.0573;02983 P001.0528;02687 P001.053\
    6;02991 P001.0570;03250 P001.0534;03496 P001.0530"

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
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-767555) 16777216, degreeTerms% "00427 1;00439 -\
    1;00977 -1;01647 -1;02486 -1;02991 -1;01643 -1;02379 -1;02983 -1;03496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00439 P001.0481;00977 P001.0523;01643 P001.0524;01647 P001.0525;02379 P001.0526;02486 P001.057\
    7;02983 P001.0528;02991 P001.0570;03496 P001.0530"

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
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00427 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2589563) 67108864, degreeTerms% "00427 1;00433 \
    -1;01225 -1;02172 -1;02679 -1;03250 -1;01643 -1;02379 -1;02983 -1;03496 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00433 P001.0481;01225 P001.0531;01643 P001.0524;02172 P001.0532;02379 P001.0526;02679 P001.057\
    3;02983 P001.0528;03250 P001.0534;03496 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-366529) 16777216, degreeTerms% "01888 1;01890 -\
    1;05128 -1;06240 -1;07147 -1;08709 -1;08554 -1;09109 -1;11962 -1;12058 -1;09558 -1;12564 -1;09\
    930 -1;12694 -1;12814 -1;12981 -1;13123 -1;13340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01890 P002.0921;05128 P002.0956;06240 P002.0926;07147 P002.0940;08709 P002.0927;08554 P002.094\
    8;09109 P002.0928;11962 P002.0941;12058 P002.0929;09558 P002.0952;12564 P002.0934;09930 P002.0\
    944;12694 P002.0935;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (171481) 16777216, degreeTerms% "01888 1;0189\
    8 -1;04511 -1;06240 -1;06103 -1;08709 -1;06238 -1;09109 -1;08707 -1;12058 -1;12323 -1;1256\
    4 -1;12384 -1;12694 -1;12560 -1;12981 -1;12690 -1;13340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01898 P002.0921;04511 P002.0922;06103 P002.0923;06238 P002.0924;08707 P002.0925;06240 P002.092\
    6;08709 P002.0927;09109 P002.0928;12058 P002.0929;12323 P002.0955;12384 P002.0931;12560 P002.0\
    932;12690 P002.0933;12564 P002.0934;12694 P002.0935;12981 P002.0936;13340 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (265161) 16777216, degreeTerms% "01888 1;01894 -\
    1;04779 -1;07147 -1;06103 -1;08709 -1;07144 -1;11962 -1;08707 -1;12058 -1;07272 -1;09930 -1;12\
    384 -1;12694 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01894 P002.0921;04779 P002.0938;06103 P002.0923;07144 P002.0939;08707 P002.0925;07147 P002.094\
    0;08709 P002.0927;11962 P002.0941;12058 P002.0929;07272 P002.0942;12384 P002.0931;09926 P002.0\
    943;12690 P002.0933;09930 P002.0944;12694 P002.0935;13123 P002.0945;13340 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1655167) 33554432, degreeTerms% "01888 1;0\
    1891 -1;05125 -1;08554 -1;06238 -1;09109 -1;07144 -1;11962 -1;08707 -1;12058 -1;09554 -1;1\
    2814 -1;12560 -1;12981 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01891 P002.0921;05125 P002.0947;06238 P002.0924;07144 P002.0939;08707 P002.0925;08554 P002.094\
    8;09109 P002.0928;11962 P002.0941;12058 P002.0929;09554 P002.0949;12560 P002.0932;09926 P002.0\
    943;12690 P002.0933;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01888 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-83137) 16777216, degreeTerms% "01888 1;01889 -\
    1;06060 -1;09558 -1;12323 -1;12564 -1;07272 -1;09930 -1;12384 -1;12694 -1;09554 -1;12814 -1;12\
    560 -1;12981 -1;09926 -1;13123 -1;12690 -1;13340 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01889 P002.0921;06060 P002.0951;12323 P002.0955;07272 P002.0942;12384 P002.0931;09554 P002.094\
    9;12560 P002.0932;09926 P002.0943;12690 P002.0933;09558 P002.0952;12564 P002.0934;09930 P002.0\
    944;12694 P002.0935;12814 P002.0950;12981 P002.0936;13123 P002.0945;13340 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2383095) 67108864, degreeTerms% "01220 1;0\
    1234 -1;04019 -1;05599 -1;04303 -1;06532 -1;05292 -1;08413 -1;05936 -1;08997 -1;06151 -1;0\
    9695 -1;06572 -1;10266 -1;08776 -1;10679 -1;09015 -1;10912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01234 P002.0680;04019 P002.0652;04303 P002.0653;05292 P002.0654;05936 P002.0655;05599 P002.065\
    6;06532 P002.0657;08413 P002.0658;08997 P002.0659;06151 P002.0660;06572 P002.0661;08776 P002.0\
    662;09015 P002.0663;09695 P002.0686;10266 P002.0693;10679 P002.0666;10912 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2287775) 67108864, degreeTerms% "01220 1;0\
    1222 -1;05127 -1;05599 -1;06122 -1;06532 -1;08264 -1;08413 -1;08742 -1;08997 -1;09555 -1;0\
    9695 -1;09687 -1;10266 -1;10394 -1;10679 -1;10692 -1;10912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01222 P002.0680;05127 P002.0676;05599 P002.0656;06122 P002.0677;06532 P002.0657;08264 P002.068\
    9;08413 P002.0658;08742 P002.0671;08997 P002.0659;09555 P002.0694;09695 P002.0686;09687 P002.0\
    679;10266 P002.0693;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-537737) 67108864, degreeTerms% "01220 1;01229 \
    -1;04038 -1;04303 -1;06122 -1;06532 -1;05347 -1;05936 -1;08742 -1;08997 -1;05631 -1;06572 -1;0\
    9687 -1;10266 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01229 P002.0680;04038 P002.0681;04303 P002.0653;05347 P002.0669;05936 P002.0655;06122 P002.067\
    7;06532 P002.0657;08742 P002.0671;08997 P002.0659;05631 P002.0682;06572 P002.0661;08425 P002.0\
    673;09015 P002.0663;09687 P002.0679;10266 P002.0693;10692 P002.0675;10912 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05040


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (3340369) 67108864, degreeTerms% "01220 1;01225 -\
    1;04923 -1;05292 -1;08264 -1;08413 -1;05347 -1;05936 -1;08742 -1;08997 -1;08280 -1;08776 -1;10\
    394 -1;10679 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01225 P002.0680;04923 P002.0688;05292 P002.0654;05347 P002.0669;05936 P002.0655;08264 P002.068\
    9;08413 P002.0658;08742 P002.0671;08997 P002.0659;08280 P002.0672;08776 P002.0662;08425 P002.0\
    673;09015 P002.0663;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01220 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1278369) 67108864, degreeTerms% "01220 1;01221 -\
    1;05165 -1;06151 -1;09555 -1;09695 -1;05631 -1;06572 -1;09687 -1;10266 -1;08280 -1;08776 -1;10\
    394 -1;10679 -1;08425 -1;09015 -1;10692 -1;10912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01221 P002.0680;05165 P002.0683;06151 P002.0660;05631 P002.0682;06572 P002.0661;08280 P002.067\
    2;08776 P002.0662;08425 P002.0673;09015 P002.0663;09555 P002.0694;09695 P002.0686;09687 P002.0\
    679;10266 P002.0693;10394 P002.0674;10679 P002.0666;10692 P002.0675;10912 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-486839) 16777216, degreeTerms% "05122 1;05128 -\
    1;16290 -1;16944 -1;17041 -1;18531 -1;18123 -1;18862 -1;21968 -1;22590 -1;18233 -1;22200 -1;19\
    073 -1;22776 -1;25680 -1;25889 -1;26040 -1;26800 -1;24150 -1;24218 -1;24736 -1;26434 -1;26500 \
    -1;26610 -1;28121 -1;28243 -1;27432 -1;28300 -1;27741 -1;28420 -1;28520 -1;28641 -1;28762 -1;2\
    8906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05128 R002.0854;16290 R002.0855;16944 R002.0856;17041 R002.0857;18531 R002.0858;18123 R002.085\
    9;18862 R002.0860;21968 R002.0861;22590 R002.0862;18233 R002.0863;22200 R002.0864;19073 R002.0\
    865;22776 R002.0866;25680 R002.0867;25889 R002.0868;26040 R002.0869;26800 R002.0870;24150 R002\
    .0871;24218 R002.0872;24736 R002.0873;26434 R002.0874;26500 R002.0875;26610 R002.0876;28121 R0\
    02.0877;28243 R002.0878;27432 R002.0925;28300 R002.0880;27741 R002.0926;28420 R002.0882;28520 \
    R002.0883;28641 R002.0884;28762 R002.0885;28906 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (649881) 67108864, degreeTerms% "05122 1;0512\
    7 -1;16418 -1;16944 -1;18390 -1;18531 -1;18434 -1;18862 -1;22526 -1;22590 -1;22059 -1;2220\
    0 -1;22687 -1;22776 -1;25842 -1;25889 -1;26734 -1;26800 -1;22151 -1;24218 -1;25743 -1;2643\
    4 -1;26072 -1;26610 -1;28177 -1;28243 -1;28269 -1;28300 -1;28354 -1;28420 -1;28575 -1;2864\
    1 -1;28828 -1;28906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05127 R002.0854;16418 R002.0887;16944 R002.0856;18390 R002.0928;18531 R002.0858;18434 R002.088\
    9;18862 R002.0860;22526 R002.0929;22590 R002.0862;22059 R002.0891;22200 R002.0864;22687 R002.0\
    892;22776 R002.0866;25842 R002.0920;25889 R002.0868;26734 R002.0894;26800 R002.0870;22151 R002\
    .0895;24218 R002.0872;25743 R002.0896;26434 R002.0874;26072 R002.0897;26610 R002.0876;28177 R0\
    02.0898;28243 R002.0878;28269 R002.0899;28300 R002.0880;28354 R002.0900;28420 R002.0882;28575 \
    R002.0901;28641 R002.0884;28828 R002.0902;28906 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-820643) 67108864, degreeTerms% "05122 1;05126 -\
    1;16704 -1;17041 -1;18390 -1;18531 -1;21832 -1;21968 -1;22526 -1;22590 -1;18946 -1;19073 -1;22\
    687 -1;22776 -1;25994 -1;26040 -1;26734 -1;26800 -1;24492 -1;24736 -1;25743 -1;26434 -1;28087 \
    -1;28121 -1;28177 -1;28243 -1;27485 -1;27741 -1;28354 -1;28420 -1;28696 -1;28762 -1;28828 -1;2\
    8906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05126 R002.0854;16704 R002.0903;17041 R002.0857;18390 R002.0928;18531 R002.0858;21832 R002.090\
    4;21968 R002.0861;22526 R002.0929;22590 R002.0862;18946 R002.0905;19073 R002.0865;22687 R002.0\
    892;22776 R002.0866;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;24492 R002\
    .0907;24736 R002.0873;25743 R002.0896;26434 R002.0874;28087 R002.0908;28121 R002.0877;28177 R0\
    02.0898;28243 R002.0878;27485 R002.0909;27741 R002.0926;28354 R002.0900;28420 R002.0882;28696 \
    R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (885085) 33554432, degreeTerms% "05122 1;0512\
    5 -1;17927 -1;18123 -1;18434 -1;18862 -1;21832 -1;21968 -1;22526 -1;22590 -1;25627 -1;2568\
    0 -1;25842 -1;25889 -1;25994 -1;26040 -1;26734 -1;26800 -1;25960 -1;26500 -1;26072 -1;2661\
    0 -1;28087 -1;28121 -1;28177 -1;28243 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;2876\
    2 -1;28828 -1;28906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05125 R002.0854;17927 R002.0911;18123 R002.0859;18434 R002.0889;18862 R002.0860;21832 R002.090\
    4;21968 R002.0861;22526 R002.0929;22590 R002.0862;25627 R002.0927;25680 R002.0867;25842 R002.0\
    920;25889 R002.0868;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;25960 R002\
    .0913;26500 R002.0875;26072 R002.0897;26610 R002.0876;28087 R002.0908;28121 R002.0877;28177 R0\
    02.0898;28243 R002.0878;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 \
    R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-130223) 33554432, degreeTerms% "05122 1;05124 -\
    1;18002 -1;18233 -1;22059 -1;22200 -1;18946 -1;19073 -1;22687 -1;22776 -1;25627 -1;25680 -1;25\
    842 -1;25889 -1;25994 -1;26040 -1;26734 -1;26800 -1;27406 -1;27432 -1;28269 -1;28300 -1;27485 \
    -1;27741 -1;28354 -1;28420 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;28762 -1;28828 -1;2\
    8906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05124 R002.0854;18002 R002.0915;18233 R002.0863;22059 R002.0891;22200 R002.0864;18946 R002.090\
    5;19073 R002.0865;22687 R002.0892;22776 R002.0866;25627 R002.0927;25680 R002.0867;25842 R002.0\
    920;25889 R002.0868;25994 R002.0906;26040 R002.0869;26734 R002.0894;26800 R002.0870;27406 R002\
    .0922;27432 R002.0925;28269 R002.0899;28300 R002.0880;27485 R002.0909;27741 R002.0926;28354 R0\
    02.0900;28420 R002.0882;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 \
    R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05122 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1172311) 67108864, degreeTerms% "05122 1;05\
    123 -1;21790 -1;24150 -1;22151 -1;24218 -1;24492 -1;24736 -1;25743 -1;26434 -1;25960 -1;26\
    500 -1;26072 -1;26610 -1;28087 -1;28121 -1;28177 -1;28243 -1;27406 -1;27432 -1;28269 -1;28\
    300 -1;27485 -1;27741 -1;28354 -1;28420 -1;28465 -1;28520 -1;28575 -1;28641 -1;28696 -1;28\
    762 -1;28828 -1;28906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05123 R002.0854;21790 R002.0917;24150 R002.0871;22151 R002.0895;24218 R002.0872;24492 R002.090\
    7;24736 R002.0873;25743 R002.0896;26434 R002.0874;25960 R002.0913;26500 R002.0875;26072 R002.0\
    897;26610 R002.0876;28087 R002.0908;28121 R002.0877;28177 R002.0898;28243 R002.0878;27406 R002\
    .0922;27432 R002.0925;28269 R002.0899;28300 R002.0880;27485 R002.0909;27741 R002.0926;28354 R0\
    02.0900;28420 R002.0882;28465 R002.0914;28520 R002.0883;28575 R002.0901;28641 R002.0884;28696 \
    R002.0910;28762 R002.0885;28828 R002.0902;28906 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-961189) 16777216, degreeTerms% "01941 1;01943 -\
    1;05135 -1;06317 -1;07207 -1;08800 -1;08580 -1;09133 -1;11979 -1;12081 -1;09592 -1;12581 -1;10\
    028 -1;12744 -1;12824 -1;13000 -1;13133 -1;13359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01943 P002.0921;05135 P002.0956;06317 P002.0926;07207 P002.0940;08800 P002.0927;08580 P002.094\
    8;09133 P002.0928;11979 P002.0941;12081 P002.0929;09592 P003.0962;12581 P002.0954;10028 P002.0\
    944;12744 P002.0958;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2188457) 67108864, degreeTerms% "01941 1;01951 \
    -1;04535 -1;06317 -1;06159 -1;08800 -1;06315 -1;09133 -1;08798 -1;12081 -1;12315 -1;12581 -1;1\
    2418 -1;12744 -1;12579 -1;13000 -1;12743 -1;13359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01951 P002.0921;04535 P002.0922;06159 P002.0923;06315 P002.0924;08798 P002.0925;06317 P002.092\
    6;08800 P002.0927;09133 P002.0928;12081 P002.0929;12315 P002.0930;12418 P002.0931;12579 P003.0\
    963;12743 P002.0933;12581 P002.0954;12744 P002.0958;13000 P002.0936;13359 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-50253) 1048576, degreeTerms% "01941 1;0194\
    7 -1;04843 -1;07207 -1;06159 -1;08800 -1;07204 -1;11979 -1;08798 -1;12081 -1;07289 -1;1002\
    8 -1;12418 -1;12744 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01947 P002.0921;04843 P002.0938;06159 P002.0923;07204 P002.0939;08798 P002.0925;07207 P002.094\
    0;08800 P002.0927;11979 P002.0941;12081 P002.0929;07289 P002.0942;12418 P002.0931;10024 P002.0\
    943;12743 P002.0933;10028 P002.0944;12744 P002.0958;13133 P002.0959;13359 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-5606943) 67108864, degreeTerms% "01941 1;0\
    1944 -1;05132 -1;08580 -1;06315 -1;09133 -1;07204 -1;11979 -1;08798 -1;12081 -1;09587 -1;1\
    2824 -1;12579 -1;13000 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01944 P002.0921;05132 P002.0947;06315 P002.0924;07204 P002.0939;08798 P002.0925;08580 P002.094\
    8;09133 P002.0928;11979 P002.0941;12081 P002.0929;09587 P003.0960;12579 P003.0963;10024 P002.0\
    943;12743 P002.0933;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01941 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-505315) 67108864, degreeTerms% "01941 1;01942 \
    -1;05996 -1;09592 -1;12315 -1;12581 -1;07289 -1;10028 -1;12418 -1;12744 -1;09587 -1;12824 -1;1\
    2579 -1;13000 -1;10024 -1;13133 -1;12743 -1;13359 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01942 P002.0921;05996 P002.0951;12315 P002.0930;07289 P002.0942;12418 P002.0931;09587 P003.096\
    0;12579 P003.0963;10024 P002.0943;12743 P002.0933;09592 P003.0962;12581 P002.0954;10028 P002.0\
    944;12744 P002.0958;12824 P003.0961;13000 P002.0936;13133 P002.0959;13359 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (68723) 33554432, degreeTerms% "05129 1;0513\
    5 -1;16291 -1;16946 -1;17044 -1;18533 -1;18124 -1;18863 -1;21969 -1;22591 -1;18235 -1;2220\
    3 -1;19076 -1;22780 -1;25681 -1;25890 -1;26042 -1;26801 -1;24156 -1;24223 -1;24739 -1;2644\
    0 -1;26508 -1;26618 -1;28122 -1;28244 -1;27434 -1;28302 -1;27743 -1;28421 -1;28521 -1;2864\
    2 -1;28763 -1;28907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05135 R002.0854;16291 R002.0855;16946 R002.0856;17044 R002.0857;18533 R002.0858;18124 R002.085\
    9;18863 R002.0860;21969 R002.0861;22591 R002.0862;18235 R002.0863;22203 R002.0864;19076 R002.0\
    865;22780 R002.0866;25681 R002.0867;25890 R002.0868;26042 R002.0869;26801 R002.0870;24156 R002\
    .0871;24223 R002.0923;24739 R002.0873;26440 R002.0924;26508 R002.0875;26618 R002.0876;28122 R0\
    02.0877;28244 R002.0878;27434 R002.0925;28302 R002.0880;27743 R002.0926;28421 R002.0882;28521 \
    R002.0883;28642 R002.0884;28763 R002.0885;28907 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1725213) 67108864, degreeTerms% "05129 1;05\
    134 -1;16424 -1;16946 -1;18397 -1;18533 -1;18447 -1;18863 -1;22534 -1;22591 -1;22061 -1;22\
    203 -1;22690 -1;22780 -1;25843 -1;25890 -1;26735 -1;26801 -1;22164 -1;24223 -1;25758 -1;26\
    440 -1;26079 -1;26618 -1;28178 -1;28244 -1;28271 -1;28302 -1;28355 -1;28421 -1;28576 -1;28\
    642 -1;28829 -1;28907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05134 R002.0854;16424 R002.0887;16946 R002.0856;18397 R002.0888;18533 R002.0858;18447 R002.088\
    9;18863 R002.0860;22534 R002.0890;22591 R002.0862;22061 R002.0891;22203 R002.0864;22690 R002.0\
    892;22780 R002.0866;25843 R002.0920;25890 R002.0868;26735 R002.0894;26801 R002.0870;22164 R002\
    .0895;24223 R002.0923;25758 R002.0896;26440 R002.0924;26079 R002.0897;26618 R002.0876;28178 R0\
    02.0898;28244 R002.0878;28271 R002.0899;28302 R002.0880;28355 R002.0900;28421 R002.0882;28576 \
    R002.0901;28642 R002.0884;28829 R002.0902;28907 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-165965) 8388608, degreeTerms% "05129 1;05133 -\
    1;16718 -1;17044 -1;18397 -1;18533 -1;21833 -1;21969 -1;22534 -1;22591 -1;18948 -1;19076 -1;22\
    690 -1;22780 -1;25998 -1;26042 -1;26735 -1;26801 -1;24512 -1;24739 -1;25758 -1;26440 -1;28088 \
    -1;28122 -1;28178 -1;28244 -1;27502 -1;27743 -1;28355 -1;28421 -1;28697 -1;28763 -1;28829 -1;2\
    8907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05133 R002.0854;16718 R002.0903;17044 R002.0857;18397 R002.0888;18533 R002.0858;21833 R002.090\
    4;21969 R002.0861;22534 R002.0890;22591 R002.0862;18948 R002.0905;19076 R002.0865;22690 R002.0\
    892;22780 R002.0866;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;24512 R002\
    .0907;24739 R002.0873;25758 R002.0896;26440 R002.0924;28088 R002.0908;28122 R002.0877;28178 R0\
    02.0898;28244 R002.0878;27502 R002.0909;27743 R002.0926;28355 R002.0900;28421 R002.0882;28697 \
    R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05040
end
end

/- ENReplay.Batches.Degree.B0079 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05056


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-45909) 33554432, degreeTerms% "05129 1;0513\
    2 -1;17928 -1;18124 -1;18447 -1;18863 -1;21833 -1;21969 -1;22534 -1;22591 -1;25623 -1;2568\
    1 -1;25843 -1;25890 -1;25998 -1;26042 -1;26735 -1;26801 -1;25965 -1;26508 -1;26079 -1;2661\
    8 -1;28088 -1;28122 -1;28178 -1;28244 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;2876\
    3 -1;28829 -1;28907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05132 R002.0854;17928 R002.0911;18124 R002.0859;18447 R002.0889;18863 R002.0860;21833 R002.090\
    4;21969 R002.0861;22534 R002.0890;22591 R002.0862;25623 R002.0927;25681 R002.0867;25843 R002.0\
    920;25890 R002.0868;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;25965 R002\
    .0913;26508 R002.0875;26079 R002.0897;26618 R002.0876;28088 R002.0908;28122 R002.0877;28178 R0\
    02.0898;28244 R002.0878;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 \
    R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (264605) 8388608, degreeTerms% "05129 1;0513\
    1 -1;18000 -1;18235 -1;22061 -1;22203 -1;18948 -1;19076 -1;22690 -1;22780 -1;25623 -1;2568\
    1 -1;25843 -1;25890 -1;25998 -1;26042 -1;26735 -1;26801 -1;27414 -1;27434 -1;28271 -1;2830\
    2 -1;27502 -1;27743 -1;28355 -1;28421 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;2876\
    3 -1;28829 -1;28907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05131 R002.0854;18000 R002.0915;18235 R002.0863;22061 R002.0891;22203 R002.0864;18948 R002.090\
    5;19076 R002.0865;22690 R002.0892;22780 R002.0866;25623 R002.0927;25681 R002.0867;25843 R002.0\
    920;25890 R002.0868;25998 R002.0906;26042 R002.0869;26735 R002.0894;26801 R002.0870;27414 R002\
    .0916;27434 R002.0925;28271 R002.0899;28302 R002.0880;27502 R002.0909;27743 R002.0926;28355 R0\
    02.0900;28421 R002.0882;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 \
    R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05129 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (265637) 8388608, degreeTerms% "05129 1;0513\
    0 -1;21795 -1;24156 -1;22164 -1;24223 -1;24512 -1;24739 -1;25758 -1;26440 -1;25965 -1;2650\
    8 -1;26079 -1;26618 -1;28088 -1;28122 -1;28178 -1;28244 -1;27414 -1;27434 -1;28271 -1;2830\
    2 -1;27502 -1;27743 -1;28355 -1;28421 -1;28466 -1;28521 -1;28576 -1;28642 -1;28697 -1;2876\
    3 -1;28829 -1;28907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05130 R002.0854;21795 R002.0917;24156 R002.0871;22164 R002.0895;24223 R002.0923;24512 R002.090\
    7;24739 R002.0873;25758 R002.0896;26440 R002.0924;25965 R002.0913;26508 R002.0875;26079 R002.0\
    897;26618 R002.0876;28088 R002.0908;28122 R002.0877;28178 R002.0898;28244 R002.0878;27414 R002\
    .0916;27434 R002.0925;28271 R002.0899;28302 R002.0880;27502 R002.0909;27743 R002.0926;28355 R0\
    02.0900;28421 R002.0882;28466 R002.0914;28521 R002.0883;28576 R002.0901;28642 R002.0884;28697 \
    R002.0910;28763 R002.0885;28829 R002.0902;28907 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 -\
    1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00097 P001.0569;00386 P001.0477;00553 P001.0478;00654 P001.0479;00703 P001.0480"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-153277) 33554432, degreeTerms% "00096 1;00097 -\
    1;00386 -1;00654 -1;00553 -1;00703 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00096 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-588451) 2097152, degreeTerms% "00096 1;0010\
    4 -1;00314 -1;00553 -2;00703 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00104 P001.0443;00314 P001.0481;00553 P001.0478;00553 P001.0482;00703 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2085823) 67108864, degreeTerms% "00368 1;00371 \
    -1;01212 -1;02747 -1;01589 -1;03007 -1;02093 -1;03201 -1;02331 -1;03447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00371 P001.0481;01212 P001.0535;01589 P001.0525;02093 P001.0532;02331 P001.0526;02747 P001.053\
    6;03007 P001.0529;03201 P001.0534;03447 P001.0530"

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
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-881069) 33554432, degreeTerms% "00368 1;00369 -\
    1;02008 -1;02747 -1;02465 -1;03007 -1;02593 -1;03201 -1;02886 -1;03447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00369 P001.0481;02008 P001.0537;02465 P003.0965;02593 P001.0533;02886 P001.0528;02747 P001.053\
    6;03007 P001.0529;03201 P001.0534;03447 P001.0530"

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
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-457279) 16777216, degreeTerms% "00368 1;00387 -\
    1;00930 -1;01589 -1;02465 -1;03007 -1;01506 -1;02331 -1;02886 -1;03447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00387 P001.0481;00930 P001.0566;01506 P001.0524;01589 P001.0525;02331 P001.0526;02465 P003.096\
    5;02886 P001.0528;03007 P001.0529;03447 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00368 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-109577) 67108864, degreeTerms% "00368 1;00377 -\
    1;01128 -1;02093 -1;02593 -1;03201 -1;01506 -1;02331 -1;02886 -1;03447 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00377 P001.0481;01128 P001.0531;01506 P001.0524;02093 P001.0532;02331 P001.0526;02593 P001.053\
    3;02886 P001.0528;03201 P001.0534;03447 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1131123) 67108864, degreeTerms% "01994 1;0\
    1996 -1;05142 -1;06380 -1;07173 -1;08884 -1;08606 -1;09151 -1;11997 -1;12127 -1;09585 -1;1\
    2577 -1;09965 -1;12722 -1;12791 -1;13019 -1;13100 -1;13378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01996 P002.0921;05142 P002.0956;06380 P002.0926;07173 P002.0940;08884 P002.0927;08606 P002.094\
    8;09151 P002.0928;11997 P002.0941;12127 P002.0929;09585 P002.0952;12577 P002.0934;09965 P002.0\
    944;12722 P002.0935;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-291847) 16777216, degreeTerms% "01994 1;02008 \
    -1;04551 -1;06380 -1;06185 -1;08884 -1;06343 -1;09151 -1;08833 -1;12127 -1;12304 -1;12577 -1;1\
    2354 -1;12722 -1;12529 -1;13019 -1;12622 -1;13378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02008 P002.0921;04551 P002.0922;06185 P002.0923;06343 P002.0924;08833 P002.0925;06380 P002.092\
    6;08884 P002.0927;09151 P002.0928;12127 P002.0929;12304 P002.0955;12354 P002.0931;12529 P003.0\
    963;12622 P002.0933;12577 P002.0934;12722 P002.0935;13019 P002.0936;13378 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (176581) 33554432, degreeTerms% "01994 1;02003 -\
    1;04812 -1;07173 -1;06185 -1;08884 -1;07118 -1;11997 -1;08833 -1;12127 -1;07242 -1;09965 -1;12\
    354 -1;12722 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02003 P002.0921;04812 P002.0938;06185 P002.0923;07118 P002.0939;08833 P002.0925;07173 P002.094\
    0;08884 P002.0927;11997 P002.0941;12127 P002.0929;07242 P002.0942;12354 P002.0931;09835 P002.0\
    943;12622 P002.0933;09965 P002.0944;12722 P002.0935;13100 P002.0945;13378 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-14361) 16777216, degreeTerms% "01994 1;01999 -\
    1;05076 -1;08606 -1;06343 -1;09151 -1;07118 -1;11997 -1;08833 -1;12127 -1;09521 -1;12791 -1;12\
    529 -1;13019 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01999 P002.0921;05076 P002.0947;06343 P002.0924;07118 P002.0939;08833 P002.0925;08606 P002.094\
    8;09151 P002.0928;11997 P002.0941;12127 P002.0929;09521 P003.0960;12529 P003.0963;09835 P002.0\
    943;12622 P002.0933;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01994 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (19147) 8388608, degreeTerms% "01994 1;01995 -1;\
    06047 -1;09585 -1;12304 -1;12577 -1;07242 -1;09965 -1;12354 -1;12722 -1;09521 -1;12791 -1;1252\
    9 -1;13019 -1;09835 -1;13100 -1;12622 -1;13378 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01995 P002.0921;06047 P002.0951;12304 P002.0955;07242 P002.0942;12354 P002.0931;09521 P003.096\
    0;12529 P003.0963;09835 P002.0943;12622 P002.0933;09585 P002.0952;12577 P002.0934;09965 P002.0\
    944;12722 P002.0935;12791 P002.0950;13019 P002.0936;13100 P002.0945;13378 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-68123) 67108864, degreeTerms% "00367 1;00386 -\
    1;00929 -1;01588 -1;01505 -1;02330 -1;02462 -1;03006 -1;02883 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00386 P001.0481;00929 P001.0523;01505 P001.0524;01588 P001.0525;02330 P001.0526;02462 P001.052\
    7;02883 P001.0528;03006 P001.0529;03446 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05072


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-730105) 16777216, degreeTerms% "00367 1;00370 -\
    1;01211 -1;01588 -1;02092 -1;02330 -1;02745 -1;03006 -1;03200 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00370 P001.0481;01211 P001.0535;01588 P001.0525;02092 P001.0532;02330 P001.0526;02745 P001.053\
    6;03006 P001.0529;03200 P001.0534;03446 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (38159) 524288, degreeTerms% "00367 1;00376 -1;01\
    126 -1;01505 -1;02092 -1;02330 -1;02587 -1;02883 -1;03200 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00376 P001.0481;01126 P001.0531;01505 P001.0524;02092 P001.0532;02330 P001.0526;02587 P001.053\
    3;02883 P001.0528;03200 P001.0534;03446 P001.0530"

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
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00367 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2288943) 67108864, degreeTerms% "00367 1;00368 \
    -1;01994 -1;02462 -1;02745 -1;03006 -1;02587 -1;02883 -1;03200 -1;03446 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00368 P001.0481;01994 P001.0537;02462 P001.0527;02587 P001.0533;02883 P001.0528;02745 P001.053\
    6;03006 P001.0529;03200 P001.0534;03446 P001.0530"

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
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-574679) 33554432, degreeTerms% "01205 1;01212 -\
    1;04013 -1;05606 -1;04293 -1;06539 -1;05285 -1;08406 -1;05926 -1;08990 -1;06126 -1;09702 -1;06\
    537 -1;10272 -1;08734 -1;10672 -1;08989 -1;10906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01212 P002.0680;04013 P002.0681;04293 P002.0653;05285 P002.0669;05926 P002.0655;06126 P002.067\
    7;06537 P002.0657;08734 P002.0671;08989 P002.0659;05606 P002.0682;06539 P002.0661;08406 P002.0\
    673;08990 P002.0663;09702 P002.0692;10272 P002.0687;10672 P002.0675;10906 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (7063) 67108864, degreeTerms% "01205 1;01206 -1;0\
    5141 -1;05606 -1;06128 -1;06539 -1;08250 -1;08406 -1;08735 -1;08990 -1;09583 -1;09702 -1;0970\
    0 -1;10272 -1;10388 -1;10672 -1;10671 -1;10906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01206 P002.0680;05141 P002.0683;06128 R002.0853;05606 P002.0682;06539 P002.0661;08250 P002.069\
    1;08735 P002.0662;08406 P002.0673;08990 P002.0663;09583 P002.0678;09700 P002.0686;09702 P002.0\
    692;10272 P002.0687;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-245247) 67108864, degreeTerms% "01205 1;01213 -\
    1;04012 -1;04293 -1;06128 -1;06539 -1;05284 -1;05926 -1;08735 -1;08990 -1;05603 -1;06537 -1;09\
    700 -1;10272 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01213 P002.0651;04012 P005.1672;04293 P002.0653;05284 P002.0654;05926 P002.0655;05603 P002.065\
    6;06537 P002.0657;08405 P002.0658;08989 P002.0659;06128 R002.0853;06539 P002.0661;08735 P002.0\
    662;08990 P002.0663;09700 P002.0686;10272 P002.0687;10671 P002.0666;10906 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1051609) 67108864, degreeTerms% "01205 1;01209 -\
    1;04911 -1;05285 -1;08250 -1;08406 -1;05284 -1;05926 -1;08735 -1;08990 -1;08247 -1;08734 -1;10\
    388 -1;10672 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01209 P002.0680;04911 P002.0690;05284 P002.0654;05285 P002.0669;05926 P002.0655;08247 P002.068\
    9;08405 P002.0658;08734 P002.0671;08989 P002.0659;08250 P002.0691;08735 P002.0662;08406 P002.0\
    673;08990 P002.0663;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01205 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-16299) 67108864, degreeTerms% "01205 1;0120\
    7 -1;05137 -1;06126 -1;09583 -1;09702 -1;05603 -1;06537 -1;09700 -1;10272 -1;08247 -1;0873\
    4 -1;10388 -1;10672 -1;08405 -1;08989 -1;10671 -1;10906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01207 P002.0651;05137 P002.0676;05603 P002.0656;06126 P002.0677;06537 P002.0657;08247 P002.068\
    9;08405 P002.0658;08734 P002.0671;08989 P002.0659;09583 P002.0678;09700 P002.0686;09702 P002.0\
    692;10272 P002.0687;10388 P002.0674;10671 P002.0666;10672 P002.0675;10906 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-497333) 67108864, degreeTerms% "05136 1;05142 -\
    1;16292 -1;16947 -1;17042 -1;18535 -1;18125 -1;18864 -1;21970 -1;22593 -1;18234 -1;22201 -1;19\
    074 -1;22777 -1;25679 -1;25891 -1;26041 -1;26802 -1;24170 -1;24234 -1;24738 -1;26454 -1;26526 \
    -1;26636 -1;28123 -1;28245 -1;27433 -1;28301 -1;27742 -1;28422 -1;28522 -1;28643 -1;28764 -1;2\
    8908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05142 R002.0854;16292 R002.0855;16947 R002.0856;17042 R002.0857;18535 R002.0858;18125 R002.085\
    9;18864 R002.0860;21970 R002.0861;22593 R002.0862;18234 R002.0863;22201 R002.0864;19074 R002.0\
    865;22777 R002.0866;25679 R002.0867;25891 R002.0868;26041 R002.0869;26802 R002.0870;24170 R002\
    .0871;24234 R002.0923;24738 R002.0873;26454 R002.0924;26526 R002.0875;26636 R002.0876;28123 R0\
    02.0877;28245 R002.0878;27433 R002.0925;28301 R002.0880;27742 R002.0926;28422 R002.0882;28522 \
    R002.0883;28643 R002.0884;28764 R002.0885;28908 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-281739) 33554432, degreeTerms% "05136 1;05141 -\
    1;16433 -1;16947 -1;18399 -1;18535 -1;18455 -1;18864 -1;22536 -1;22593 -1;22060 -1;22201 -1;22\
    688 -1;22777 -1;25846 -1;25891 -1;26736 -1;26802 -1;22179 -1;24234 -1;25775 -1;26454 -1;26089 \
    -1;26636 -1;28179 -1;28245 -1;28270 -1;28301 -1;28356 -1;28422 -1;28577 -1;28643 -1;28830 -1;2\
    8908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05141 R002.0854;16433 R002.0887;16947 R002.0856;18399 R002.0888;18535 R002.0858;18455 R002.088\
    9;18864 R002.0860;22536 R002.0890;22593 R002.0862;22060 R002.0891;22201 R002.0864;22688 R002.0\
    892;22777 R002.0866;25846 R002.0920;25891 R002.0868;26736 R002.0894;26802 R002.0870;22179 R002\
    .0895;24234 R002.0923;25775 R002.0896;26454 R002.0924;26089 R002.0897;26636 R002.0876;28179 R0\
    02.0898;28245 R002.0878;28270 R002.0899;28301 R002.0880;28356 R002.0900;28422 R002.0882;28577 \
    R002.0901;28643 R002.0884;28830 R002.0902;28908 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-159711) 33554432, degreeTerms% "05136 1;05\
    140 -1;16709 -1;17042 -1;18399 -1;18535 -1;21834 -1;21970 -1;22536 -1;22593 -1;18947 -1;19\
    074 -1;22688 -1;22777 -1;25995 -1;26041 -1;26736 -1;26802 -1;24503 -1;24738 -1;25775 -1;26\
    454 -1;28089 -1;28123 -1;28179 -1;28245 -1;27491 -1;27742 -1;28356 -1;28422 -1;28698 -1;28\
    764 -1;28830 -1;28908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05140 R002.0854;16709 R002.0903;17042 R002.0857;18399 R002.0888;18535 R002.0858;21834 R002.090\
    4;21970 R002.0861;22536 R002.0890;22593 R002.0862;18947 R002.0905;19074 R002.0865;22688 R002.0\
    892;22777 R002.0866;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;24503 R002\
    .0907;24738 R002.0873;25775 R002.0896;26454 R002.0924;28089 R002.0908;28123 R002.0877;28179 R0\
    02.0898;28245 R002.0878;27491 R002.0909;27742 R002.0926;28356 R002.0900;28422 R002.0882;28698 \
    R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (1219741) 67108864, degreeTerms% "05136 1;05\
    139 -1;17925 -1;18125 -1;18455 -1;18864 -1;21834 -1;21970 -1;22536 -1;22593 -1;25625 -1;25\
    679 -1;25846 -1;25891 -1;25995 -1;26041 -1;26736 -1;26802 -1;25971 -1;26526 -1;26089 -1;26\
    636 -1;28089 -1;28123 -1;28179 -1;28245 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28\
    764 -1;28830 -1;28908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05139 R002.0854;17925 R002.0930;18125 R002.0859;18455 R002.0889;18864 R002.0860;21834 R002.090\
    4;21970 R002.0861;22536 R002.0890;22593 R002.0862;25625 R002.0927;25679 R002.0867;25846 R002.0\
    920;25891 R002.0868;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;25971 R002\
    .0931;26526 R002.0875;26089 R002.0897;26636 R002.0876;28089 R002.0908;28123 R002.0877;28179 R0\
    02.0898;28245 R002.0878;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 \
    R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (368827) 33554432, degreeTerms% "05136 1;05138 -\
    1;18003 -1;18234 -1;22060 -1;22201 -1;18947 -1;19074 -1;22688 -1;22777 -1;25625 -1;25679 -1;25\
    846 -1;25891 -1;25995 -1;26041 -1;26736 -1;26802 -1;27411 -1;27433 -1;28270 -1;28301 -1;27491 \
    -1;27742 -1;28356 -1;28422 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28764 -1;28830 -1;2\
    8908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05138 R002.0854;18003 R002.0915;18234 R002.0863;22060 R002.0891;22201 R002.0864;18947 R002.090\
    5;19074 R002.0865;22688 R002.0892;22777 R002.0866;25625 R002.0927;25679 R002.0867;25846 R002.0\
    920;25891 R002.0868;25995 R002.0906;26041 R002.0869;26736 R002.0894;26802 R002.0870;27411 R002\
    .0916;27433 R002.0925;28270 R002.0899;28301 R002.0880;27491 R002.0909;27742 R002.0926;28356 R0\
    02.0900;28422 R002.0882;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 \
    R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05136 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (154799) 16777216, degreeTerms% "05136 1;05137 -\
    1;21800 -1;24170 -1;22179 -1;24234 -1;24503 -1;24738 -1;25775 -1;26454 -1;25971 -1;26526 -1;26\
    089 -1;26636 -1;28089 -1;28123 -1;28179 -1;28245 -1;27411 -1;27433 -1;28270 -1;28301 -1;27491 \
    -1;27742 -1;28356 -1;28422 -1;28467 -1;28522 -1;28577 -1;28643 -1;28698 -1;28764 -1;28830 -1;2\
    8908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05137 R002.0854;21800 R002.0917;24170 R002.0871;22179 R002.0895;24234 R002.0923;24503 R002.090\
    7;24738 R002.0873;25775 R002.0896;26454 R002.0924;25971 R002.0931;26526 R002.0875;26089 R002.0\
    897;26636 R002.0876;28089 R002.0908;28123 R002.0877;28179 R002.0898;28245 R002.0878;27411 R002\
    .0916;27433 R002.0925;28270 R002.0899;28301 R002.0880;27491 R002.0909;27742 R002.0926;28356 R0\
    02.0900;28422 R002.0882;28467 R002.0914;28522 R002.0883;28577 R002.0901;28643 R002.0884;28698 \
    R002.0910;28764 R002.0885;28830 R002.0902;28908 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-953471) 33554432, degreeTerms% "00402 1;00414 \
    -1;00947 -1;01627 -1;01623 -1;02364 -1;02423 -1;02934 -1;02925 -1;03467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00414 P001.0481;00947 P001.0523;01623 P002.0684;01627 P001.0525;02364 P002.0685;02423 P001.057\
    7;02925 P001.0528;02934 P001.0570;03467 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3632357) 67108864, degreeTerms% "00402 1;0040\
    5 -1;01248 -1;01627 -1;02155 -1;02364 -1;02630 -1;02934 -1;03221 -1;03467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00405 P001.0481;01248 P001.0535;01627 P001.0525;02155 P001.0532;02364 P002.0685;02630 P001.053\
    6;02934 P001.0570;03221 P001.0534;03467 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05088


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (603045) 33554432, degreeTerms% "00402 1;0040\
    8 -1;01244 -1;01623 -1;02155 -1;02364 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00408 P001.0481;01244 P001.0572;01623 P002.0684;02155 P001.0532;02364 P002.0685;02621 P001.057\
    3;02925 P001.0528;03221 P001.0534;03467 P001.0530"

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
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00402 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-298299) 33554432, degreeTerms% "00402 1;00403 -\
    1;01835 -1;02423 -1;02630 -1;02934 -1;02621 -1;02925 -1;03221 -1;03467 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00403 P001.0481;01835 P001.0537;02423 P001.0577;02621 P001.0573;02925 P001.0528;02630 P001.053\
    6;02934 P001.0570;03221 P001.0534;03467 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-491367) 16777216, degreeTerms% "01241 1;01255 -\
    1;04026 -1;05620 -1;04310 -1;06553 -1;05341 -1;08420 -1;05950 -1;09004 -1;06163 -1;09669 -1;06\
    614 -1;10250 -1;08867 -1;10686 -1;09076 -1;10919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01255 P002.0680;04026 P002.0652;04310 P002.0653;05341 P002.0654;05950 P002.0655;05620 P002.065\
    6;06553 P002.0657;08420 P002.0658;09004 P002.0659;06163 P002.0660;06614 P002.0661;08867 P002.0\
    662;09076 P002.0663;09669 P002.0664;10250 P002.0665;10686 P002.0666;10919 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5029539) 67108864, degreeTerms% "01241 1;01243 \
    -1;05148 -1;05620 -1;06140 -1;06553 -1;08276 -1;08420 -1;08763 -1;09004 -1;09537 -1;09669 -1;0\
    9708 -1;10250 -1;10401 -1;10686 -1;10720 -1;10919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01243 P002.0680;05148 P002.0676;05620 P002.0656;06140 R002.0918;06553 P002.0657;08276 P002.067\
    0;08420 P002.0658;08763 P002.0671;09004 P002.0659;09537 P002.0678;09669 P002.0664;09708 P002.0\
    679;10250 P002.0665;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (18801) 33554432, degreeTerms% "01241 1;01250 -1;\
    04063 -1;04310 -1;06140 -1;06553 -1;05389 -1;05950 -1;08763 -1;09004 -1;05645 -1;06614 -1;0970\
    8 -1;10250 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01250 P002.0680;04063 R002.0919;04310 P002.0653;05389 P002.0669;05950 P002.0655;06140 R002.091\
    8;06553 P002.0657;08763 P002.0671;09004 P002.0659;05645 P002.0682;06614 P002.0661;08466 P002.0\
    673;09076 P002.0663;09708 P002.0679;10250 P002.0665;10720 P002.0675;10919 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1996713) 67108864, degreeTerms% "01241 1;01246 -\
    1;04928 -1;05341 -1;08276 -1;08420 -1;05389 -1;05950 -1;08763 -1;09004 -1;08314 -1;08867 -1;10\
    401 -1;10686 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01246 P002.0680;04928 P002.0668;05341 P002.0654;05389 P002.0669;05950 P002.0655;08276 P002.067\
    0;08420 P002.0658;08763 P002.0671;09004 P002.0659;08314 P002.0672;08867 P002.0662;08466 P002.0\
    673;09076 P002.0663;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01241 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1687565) 67108864, degreeTerms% "01241 1;01242 \
    -1;05172 -1;06163 -1;09537 -1;09669 -1;05645 -1;06614 -1;09708 -1;10250 -1;08314 -1;08867 -1;1\
    0401 -1;10686 -1;08466 -1;09076 -1;10720 -1;10919 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01242 P002.0680;05172 P002.0683;06163 P002.0660;05645 P002.0682;06614 P002.0661;08314 P002.067\
    2;08867 P002.0662;08466 P002.0673;09076 P002.0663;09537 P002.0678;09669 P002.0664;09708 P002.0\
    679;10250 P002.0665;10401 P002.0674;10686 P002.0666;10720 P002.0675;10919 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-585115) 33554432, degreeTerms% "05143 1;05149 -\
    1;16293 -1;16954 -1;17045 -1;18536 -1;18140 -1;18873 -1;21973 -1;22594 -1;18237 -1;22205 -1;19\
    077 -1;22781 -1;25682 -1;25892 -1;26043 -1;26803 -1;24164 -1;24231 -1;24728 -1;26450 -1;26532 \
    -1;26642 -1;28124 -1;28246 -1;27428 -1;28303 -1;27736 -1;28423 -1;28523 -1;28644 -1;28765 -1;2\
    8909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05149 R002.0854;16293 R002.0855;16954 R002.0856;17045 R002.0857;18536 R002.0858;18140 R002.085\
    9;18873 R002.0860;21973 R002.0861;22594 R002.0862;18237 R002.0863;22205 R002.0864;19077 R002.0\
    865;22781 R002.0866;25682 R002.0867;25892 R002.0868;26043 R002.0869;26803 R002.0870;24164 R002\
    .0871;24231 R002.0872;24728 R002.0873;26450 R002.0874;26532 R002.0875;26642 R002.0876;28124 R0\
    02.0877;28246 R002.0878;27428 R002.0879;28303 R002.0880;27736 R002.0881;28423 R002.0882;28523 \
    R002.0883;28644 R002.0884;28765 R002.0885;28909 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4148891) 67108864, degreeTerms% "05143 1;05\
    148 -1;16434 -1;16954 -1;18400 -1;18536 -1;18461 -1;18873 -1;22538 -1;22594 -1;22063 -1;22\
    205 -1;22691 -1;22781 -1;25847 -1;25892 -1;26737 -1;26803 -1;22166 -1;24231 -1;25768 -1;26\
    450 -1;26091 -1;26642 -1;28180 -1;28246 -1;28272 -1;28303 -1;28357 -1;28423 -1;28578 -1;28\
    644 -1;28831 -1;28909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05148 R002.0854;16434 R002.0887;16954 R002.0856;18400 R002.0888;18536 R002.0858;18461 R002.088\
    9;18873 R002.0860;22538 R002.0890;22594 R002.0862;22063 R002.0891;22205 R002.0864;22691 R002.0\
    892;22781 R002.0866;25847 R002.0920;25892 R002.0868;26737 R002.0894;26803 R002.0870;22166 R002\
    .0895;24231 R002.0872;25768 R002.0896;26450 R002.0874;26091 R002.0897;26642 R002.0876;28180 R0\
    02.0898;28246 R002.0878;28272 R002.0899;28303 R002.0880;28357 R002.0900;28423 R002.0882;28578 \
    R002.0901;28644 R002.0884;28831 R002.0902;28909 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-362785) 16777216, degreeTerms% "05143 1;05147 -\
    1;16719 -1;17045 -1;18400 -1;18536 -1;21837 -1;21973 -1;22538 -1;22594 -1;18949 -1;19077 -1;22\
    691 -1;22781 -1;25999 -1;26043 -1;26737 -1;26803 -1;24506 -1;24728 -1;25768 -1;26450 -1;28090 \
    -1;28124 -1;28180 -1;28246 -1;27495 -1;27736 -1;28357 -1;28423 -1;28699 -1;28765 -1;28831 -1;2\
    8909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05147 R002.0854;16719 R002.0903;17045 R002.0857;18400 R002.0888;18536 R002.0858;21837 R002.090\
    4;21973 R002.0861;22538 R002.0890;22594 R002.0862;18949 R002.0905;19077 R002.0865;22691 R002.0\
    892;22781 R002.0866;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;24506 R002\
    .0907;24728 R002.0873;25768 R002.0896;26450 R002.0874;28090 R002.0908;28124 R002.0877;28180 R0\
    02.0898;28246 R002.0878;27495 R002.0909;27736 R002.0881;28357 R002.0900;28423 R002.0882;28699 \
    R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (250361) 8388608, degreeTerms% "05143 1;0514\
    6 -1;17935 -1;18140 -1;18461 -1;18873 -1;21837 -1;21973 -1;22538 -1;22594 -1;25628 -1;2568\
    2 -1;25847 -1;25892 -1;25999 -1;26043 -1;26737 -1;26803 -1;25973 -1;26532 -1;26091 -1;2664\
    2 -1;28090 -1;28124 -1;28180 -1;28246 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;2876\
    5 -1;28831 -1;28909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05146 R002.0854;17935 R002.0911;18140 R002.0859;18461 R002.0889;18873 R002.0860;21837 R002.090\
    4;21973 R002.0861;22538 R002.0890;22594 R002.0862;25628 R002.0912;25682 R002.0867;25847 R002.0\
    920;25892 R002.0868;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;25973 R002\
    .0913;26532 R002.0875;26091 R002.0897;26642 R002.0876;28090 R002.0908;28124 R002.0877;28180 R0\
    02.0898;28246 R002.0878;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 \
    R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1159943) 33554432, degreeTerms% "05143 1;0\
    5145 -1;18004 -1;18237 -1;22063 -1;22205 -1;18949 -1;19077 -1;22691 -1;22781 -1;25628 -1;2\
    5682 -1;25847 -1;25892 -1;25999 -1;26043 -1;26737 -1;26803 -1;27403 -1;27428 -1;28272 -1;2\
    8303 -1;27495 -1;27736 -1;28357 -1;28423 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;2\
    8765 -1;28831 -1;28909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05145 R002.0854;18004 R002.0915;18237 R002.0863;22063 R002.0891;22205 R002.0864;18949 R002.090\
    5;19077 R002.0865;22691 R002.0892;22781 R002.0866;25628 R002.0912;25682 R002.0867;25847 R002.0\
    920;25892 R002.0868;25999 R002.0906;26043 R002.0869;26737 R002.0894;26803 R002.0870;27403 R002\
    .0916;27428 R002.0879;28272 R002.0899;28303 R002.0880;27495 R002.0909;27736 R002.0881;28357 R0\
    02.0900;28423 R002.0882;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 \
    R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05143 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-784523) 67108864, degreeTerms% "05143 1;05\
    144 -1;21785 -1;24164 -1;22166 -1;24231 -1;24506 -1;24728 -1;25768 -1;26450 -1;25973 -1;26\
    532 -1;26091 -1;26642 -1;28090 -1;28124 -1;28180 -1;28246 -1;27403 -1;27428 -1;28272 -1;28\
    303 -1;27495 -1;27736 -1;28357 -1;28423 -1;28468 -1;28523 -1;28578 -1;28644 -1;28699 -1;28\
    765 -1;28831 -1;28909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05144 R002.0854;21785 R002.0921;24164 R002.0871;22166 R002.0895;24231 R002.0872;24506 R002.090\
    7;24728 R002.0873;25768 R002.0896;26450 R002.0874;25973 R002.0913;26532 R002.0875;26091 R002.0\
    897;26642 R002.0876;28090 R002.0908;28124 R002.0877;28180 R002.0898;28246 R002.0878;27403 R002\
    .0916;27428 R002.0879;28272 R002.0899;28303 R002.0880;27495 R002.0909;27736 R002.0881;28357 R0\
    02.0900;28423 R002.0882;28468 R002.0914;28523 R002.0883;28578 R002.0901;28644 R002.0884;28699 \
    R002.0910;28765 R002.0885;28831 R002.0902;28909 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5642005) 67108864, degreeTerms% "01260 1;0\
    1267 -1;04046 -1;05627 -1;04315 -1;06567 -1;05355 -1;08433 -1;05955 -1;09023 -1;06144 -1;0\
    9681 -1;06565 -1;10261 -1;08783 -1;10700 -1;09022 -1;10925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01267 P002.0680;04046 P002.0681;04315 P002.0653;05355 P002.0669;05955 P002.0655;06144 P002.067\
    7;06565 P002.0657;08783 P002.0671;09022 P002.0659;05627 P002.0682;06567 P002.0661;08433 P002.0\
    673;09023 P002.0663;09681 P002.0679;10261 P002.0665;10700 P002.0675;10925 P002.0667"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-7561073) 67108864, degreeTerms% "01260 1;0\
    1261 -1;05155 -1;05627 -1;06147 -1;06567 -1;08286 -1;08433 -1;08784 -1;09023 -1;09550 -1;0\
    9681 -1;09680 -1;10261 -1;10407 -1;10700 -1;10699 -1;10925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01261 P002.0680;05155 P002.0683;06147 P002.0660;05627 P002.0682;06567 P002.0661;08286 P002.067\
    2;08784 P002.0662;08433 P002.0673;09023 P002.0663;09550 P002.0678;09680 P002.0664;09681 P002.0\
    679;10261 P002.0665;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-763965) 16777216, degreeTerms% "01260 1;01268 \
    -1;04045 -1;04315 -1;06147 -1;06567 -1;05354 -1;05955 -1;08784 -1;09023 -1;05624 -1;06565 -1;0\
    9680 -1;10261 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01268 P002.0651;04045 P002.0652;04315 P002.0653;05354 P002.0654;05955 P002.0655;05624 P002.065\
    6;06565 P002.0657;08432 P002.0658;09022 P002.0659;06147 P002.0660;06567 P002.0661;08784 P002.0\
    662;09023 P002.0663;09680 P002.0664;10261 P002.0665;10699 P002.0666;10925 P002.0667"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05104


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-5350017) 67108864, degreeTerms% "01260 1;01264 \
    -1;04932 -1;05355 -1;08286 -1;08433 -1;05354 -1;05955 -1;08784 -1;09023 -1;08285 -1;08783 -1;1\
    0407 -1;10700 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01264 P002.0680;04932 P002.0668;05354 P002.0654;05355 P002.0669;05955 P002.0655;08285 P002.067\
    0;08432 P002.0658;08783 P002.0671;09022 P002.0659;08286 P002.0672;08784 P002.0662;08433 P002.0\
    673;09023 P002.0663;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01260 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-919831) 33554432, degreeTerms% "01260 1;01262 -\
    1;05151 -1;06144 -1;09550 -1;09681 -1;05624 -1;06565 -1;09680 -1;10261 -1;08285 -1;08783 -1;10\
    407 -1;10700 -1;08432 -1;09022 -1;10699 -1;10925 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01262 P002.0651;05151 P002.0676;05624 P002.0656;06144 P002.0677;06565 P002.0657;08285 P002.067\
    0;08432 P002.0658;08783 P002.0671;09022 P002.0659;09550 P002.0678;09680 P002.0664;09681 P002.0\
    679;10261 P002.0665;10407 P002.0674;10699 P002.0666;10700 P002.0675;10925 P002.0667"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4626053) 67108864, degreeTerms% "05150 1;05\
    156 -1;16295 -1;16955 -1;17046 -1;18537 -1;18141 -1;18874 -1;21974 -1;22595 -1;18238 -1;22\
    206 -1;19079 -1;22783 -1;25684 -1;25896 -1;26045 -1;26808 -1;24149 -1;24217 -1;24730 -1;26\
    433 -1;26502 -1;26612 -1;28126 -1;28247 -1;27430 -1;28305 -1;27739 -1;28424 -1;28524 -1;28\
    645 -1;28766 -1;28910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05156 R002.0854;16295 R002.0855;16955 R002.0856;17046 R002.0857;18537 R002.0858;18141 R002.085\
    9;18874 R002.0860;21974 R002.0861;22595 R002.0862;18238 R002.0863;22206 R002.0864;19079 R002.0\
    865;22783 R002.0866;25684 R002.0867;25896 R002.0868;26045 R002.0869;26808 R002.0870;24149 R002\
    .0871;24217 R002.0872;24730 R002.0873;26433 R002.0874;26502 R002.0875;26612 R002.0876;28126 R0\
    02.0877;28247 R002.0878;27430 R002.0879;28305 R002.0880;27739 R002.0881;28424 R002.0882;28524 \
    R002.0883;28645 R002.0884;28766 R002.0885;28910 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-4634031) 67108864, degreeTerms% "05150 1;05\
    155 -1;16419 -1;16955 -1;18391 -1;18537 -1;18436 -1;18874 -1;22527 -1;22595 -1;22064 -1;22\
    206 -1;22692 -1;22783 -1;25849 -1;25896 -1;26742 -1;26808 -1;22148 -1;24217 -1;25742 -1;26\
    433 -1;26073 -1;26612 -1;28181 -1;28247 -1;28274 -1;28305 -1;28358 -1;28424 -1;28579 -1;28\
    645 -1;28832 -1;28910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05155 R002.0854;16419 R002.0887;16955 R002.0856;18391 R002.0928;18537 R002.0858;18436 R002.088\
    9;18874 R002.0860;22527 R002.0929;22595 R002.0862;22064 R002.0891;22206 R002.0864;22692 R002.0\
    892;22783 R002.0866;25849 R002.0920;25896 R002.0868;26742 R002.0894;26808 R002.0870;22148 R002\
    .0895;24217 R002.0872;25742 R002.0896;26433 R002.0874;26073 R002.0897;26612 R002.0876;28181 R0\
    02.0898;28247 R002.0878;28274 R002.0899;28305 R002.0880;28358 R002.0900;28424 R002.0882;28579 \
    R002.0901;28645 R002.0884;28832 R002.0902;28910 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (477873) 16777216, degreeTerms% "05150 1;0515\
    4 -1;16705 -1;17046 -1;18391 -1;18537 -1;21838 -1;21974 -1;22527 -1;22595 -1;18950 -1;1907\
    9 -1;22692 -1;22783 -1;26001 -1;26045 -1;26742 -1;26808 -1;24491 -1;24730 -1;25742 -1;2643\
    3 -1;28092 -1;28126 -1;28181 -1;28247 -1;27484 -1;27739 -1;28358 -1;28424 -1;28700 -1;2876\
    6 -1;28832 -1;28910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05154 R002.0854;16705 R002.0903;17046 R002.0857;18391 R002.0928;18537 R002.0858;21838 R002.090\
    4;21974 R002.0861;22527 R002.0929;22595 R002.0862;18950 R002.0905;19079 R002.0865;22692 R002.0\
    892;22783 R002.0866;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;24491 R002\
    .0907;24730 R002.0873;25742 R002.0896;26433 R002.0874;28092 R002.0908;28126 R002.0877;28181 R0\
    02.0898;28247 R002.0878;27484 R002.0909;27739 R002.0881;28358 R002.0900;28424 R002.0882;28700 \
    R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1931821) 67108864, degreeTerms% "05150 1;05153 -\
    1;17937 -1;18141 -1;18436 -1;18874 -1;21838 -1;21974 -1;22527 -1;22595 -1;25631 -1;25684 -1;25\
    849 -1;25896 -1;26001 -1;26045 -1;26742 -1;26808 -1;25961 -1;26502 -1;26073 -1;26612 -1;28092 \
    -1;28126 -1;28181 -1;28247 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;2\
    8910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05153 R002.0854;17937 R002.0911;18141 R002.0859;18436 R002.0889;18874 R002.0860;21838 R002.090\
    4;21974 R002.0861;22527 R002.0929;22595 R002.0862;25631 R002.0912;25684 R002.0867;25849 R002.0\
    920;25896 R002.0868;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;25961 R002\
    .0913;26502 R002.0875;26073 R002.0897;26612 R002.0876;28092 R002.0908;28126 R002.0877;28181 R0\
    02.0898;28247 R002.0878;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 \
    R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-192813) 67108864, degreeTerms% "05150 1;05152 -\
    1;18007 -1;18238 -1;22064 -1;22206 -1;18950 -1;19079 -1;22692 -1;22783 -1;25631 -1;25684 -1;25\
    849 -1;25896 -1;26001 -1;26045 -1;26742 -1;26808 -1;27405 -1;27430 -1;28274 -1;28305 -1;27484 \
    -1;27739 -1;28358 -1;28424 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;2\
    8910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05152 R002.0854;18007 R002.0915;18238 R002.0863;22064 R002.0891;22206 R002.0864;18950 R002.090\
    5;19079 R002.0865;22692 R002.0892;22783 R002.0866;25631 R002.0912;25684 R002.0867;25849 R002.0\
    920;25896 R002.0868;26001 R002.0906;26045 R002.0869;26742 R002.0894;26808 R002.0870;27405 R002\
    .0916;27430 R002.0879;28274 R002.0899;28305 R002.0880;27484 R002.0909;27739 R002.0881;28358 R0\
    02.0900;28424 R002.0882;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 \
    R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05150 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-642479) 67108864, degreeTerms% "05150 1;05151 -\
    1;21787 -1;24149 -1;22148 -1;24217 -1;24491 -1;24730 -1;25742 -1;26433 -1;25961 -1;26502 -1;26\
    073 -1;26612 -1;28092 -1;28126 -1;28181 -1;28247 -1;27405 -1;27430 -1;28274 -1;28305 -1;27484 \
    -1;27739 -1;28358 -1;28424 -1;28469 -1;28524 -1;28579 -1;28645 -1;28700 -1;28766 -1;28832 -1;2\
    8910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05151 R002.0854;21787 R002.0917;24149 R002.0871;22148 R002.0895;24217 R002.0872;24491 R002.090\
    7;24730 R002.0873;25742 R002.0896;26433 R002.0874;25961 R002.0913;26502 R002.0875;26073 R002.0\
    897;26612 R002.0876;28092 R002.0908;28126 R002.0877;28181 R002.0898;28247 R002.0878;27405 R002\
    .0916;27430 R002.0879;28274 R002.0899;28305 R002.0880;27484 R002.0909;27739 R002.0881;28358 R0\
    02.0900;28424 R002.0882;28469 R002.0914;28524 R002.0883;28579 R002.0901;28645 R002.0884;28700 \
    R002.0910;28766 R002.0885;28832 R002.0902;28910 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5636949) 67108864, degreeTerms% "05157 1;05\
    163 -1;16296 -1;16957 -1;17048 -1;18539 -1;18142 -1;18875 -1;21975 -1;22596 -1;18240 -1;22\
    209 -1;19082 -1;22787 -1;25685 -1;25897 -1;26047 -1;26809 -1;24155 -1;24223 -1;24733 -1;26\
    440 -1;26510 -1;26620 -1;28127 -1;28248 -1;27434 -1;28307 -1;27743 -1;28425 -1;28525 -1;28\
    646 -1;28767 -1;28911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05163 R002.0854;16296 R002.0855;16957 R002.0856;17048 R002.0857;18539 R002.0858;18142 R002.085\
    9;18875 R002.0860;21975 R002.0861;22596 R002.0862;18240 R002.0863;22209 R002.0864;19082 R002.0\
    865;22787 R002.0866;25685 R002.0867;25897 R002.0868;26047 R002.0869;26809 R002.0870;24155 R002\
    .0871;24223 R002.0872;24733 R002.0873;26440 R002.0874;26510 R002.0875;26620 R002.0876;28127 R0\
    02.0877;28248 R002.0878;27434 R002.0879;28307 R002.0880;27743 R002.0881;28425 R002.0882;28525 \
    R002.0883;28646 R002.0884;28767 R002.0885;28911 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4905669) 67108864, degreeTerms% "05157 1;05\
    162 -1;16425 -1;16957 -1;18401 -1;18539 -1;18449 -1;18875 -1;22539 -1;22596 -1;22066 -1;22\
    209 -1;22695 -1;22787 -1;25850 -1;25897 -1;26743 -1;26809 -1;22161 -1;24223 -1;25757 -1;26\
    440 -1;26080 -1;26620 -1;28182 -1;28248 -1;28276 -1;28307 -1;28359 -1;28425 -1;28580 -1;28\
    646 -1;28833 -1;28911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05162 R002.0854;16425 R002.0887;16957 R002.0856;18401 R002.0888;18539 R002.0858;18449 R002.088\
    9;18875 R002.0860;22539 R002.0890;22596 R002.0862;22066 R002.0891;22209 R002.0864;22695 R002.0\
    892;22787 R002.0866;25850 R002.0920;25897 R002.0868;26743 R002.0894;26809 R002.0870;22161 R002\
    .0895;24223 R002.0872;25757 R002.0896;26440 R002.0874;26080 R002.0897;26620 R002.0876;28182 R0\
    02.0898;28248 R002.0878;28276 R002.0899;28307 R002.0880;28359 R002.0900;28425 R002.0882;28580 \
    R002.0901;28646 R002.0884;28833 R002.0902;28911 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (675381) 16777216, degreeTerms% "05157 1;05161 -\
    1;16720 -1;17048 -1;18401 -1;18539 -1;21839 -1;21975 -1;22539 -1;22596 -1;18952 -1;19082 -1;22\
    695 -1;22787 -1;26005 -1;26047 -1;26743 -1;26809 -1;24509 -1;24733 -1;25757 -1;26440 -1;28093 \
    -1;28127 -1;28182 -1;28248 -1;27498 -1;27743 -1;28359 -1;28425 -1;28701 -1;28767 -1;28833 -1;2\
    8911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05161 R002.0854;16720 R002.0903;17048 R002.0857;18401 R002.0888;18539 R002.0858;21839 R002.090\
    4;21975 R002.0861;22539 R002.0890;22596 R002.0862;18952 R002.0905;19082 R002.0865;22695 R002.0\
    892;22787 R002.0866;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;24509 R002\
    .0907;24733 R002.0873;25757 R002.0896;26440 R002.0874;28093 R002.0908;28127 R002.0877;28182 R0\
    02.0898;28248 R002.0878;27498 R002.0909;27743 R002.0881;28359 R002.0900;28425 R002.0882;28701 \
    R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (2768701) 67108864, degreeTerms% "05157 1;05\
    160 -1;17938 -1;18142 -1;18449 -1;18875 -1;21839 -1;21975 -1;22539 -1;22596 -1;25629 -1;25\
    685 -1;25850 -1;25897 -1;26005 -1;26047 -1;26743 -1;26809 -1;25966 -1;26510 -1;26080 -1;26\
    620 -1;28093 -1;28127 -1;28182 -1;28248 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;28\
    767 -1;28833 -1;28911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05160 R002.0854;17938 R002.0911;18142 R002.0859;18449 R002.0889;18875 R002.0860;21839 R002.090\
    4;21975 R002.0861;22539 R002.0890;22596 R002.0862;25629 R002.0927;25685 R002.0867;25850 R002.0\
    920;25897 R002.0868;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;25966 R002\
    .0913;26510 R002.0875;26080 R002.0897;26620 R002.0876;28093 R002.0908;28127 R002.0877;28182 R0\
    02.0898;28248 R002.0878;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 \
    R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1797125) 67108864, degreeTerms% "05157 1;05\
    159 -1;18005 -1;18240 -1;22066 -1;22209 -1;18952 -1;19082 -1;22695 -1;22787 -1;25629 -1;25\
    685 -1;25850 -1;25897 -1;26005 -1;26047 -1;26743 -1;26809 -1;27409 -1;27434 -1;28276 -1;28\
    307 -1;27498 -1;27743 -1;28359 -1;28425 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;28\
    767 -1;28833 -1;28911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05159 R002.0854;18005 R002.0915;18240 R002.0863;22066 R002.0891;22209 R002.0864;18952 R002.090\
    5;19082 R002.0865;22695 R002.0892;22787 R002.0866;25629 R002.0927;25685 R002.0867;25850 R002.0\
    920;25897 R002.0868;26005 R002.0906;26047 R002.0869;26743 R002.0894;26809 R002.0870;27409 R002\
    .0916;27434 R002.0879;28276 R002.0899;28307 R002.0880;27498 R002.0909;27743 R002.0881;28359 R0\
    02.0900;28425 R002.0882;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 \
    R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05157 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-4507667) 67108864, degreeTerms% "05157 1;0\
    5158 -1;21788 -1;24155 -1;22161 -1;24223 -1;24509 -1;24733 -1;25757 -1;26440 -1;25966 -1;2\
    6510 -1;26080 -1;26620 -1;28093 -1;28127 -1;28182 -1;28248 -1;27409 -1;27434 -1;28276 -1;2\
    8307 -1;27498 -1;27743 -1;28359 -1;28425 -1;28470 -1;28525 -1;28580 -1;28646 -1;28701 -1;2\
    8767 -1;28833 -1;28911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05158 R002.0854;21788 R002.0921;24155 R002.0871;22161 R002.0895;24223 R002.0872;24509 R002.090\
    7;24733 R002.0873;25757 R002.0896;26440 R002.0874;25966 R002.0913;26510 R002.0875;26080 R002.0\
    897;26620 R002.0876;28093 R002.0908;28127 R002.0877;28182 R002.0898;28248 R002.0878;27409 R002\
    .0916;27434 R002.0879;28276 R002.0899;28307 R002.0880;27498 R002.0909;27743 R002.0881;28359 R0\
    02.0900;28425 R002.0882;28470 R002.0914;28525 R002.0883;28580 R002.0901;28646 R002.0884;28701 \
    R002.0910;28767 R002.0885;28833 R002.0902;28911 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (3361291) 67108864, degreeTerms% "00426 1;00438 \
    -1;00975 -1;01646 -1;01642 -1;02378 -1;02480 -1;02989 -1;02980 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00438 P001.0481;00975 P001.0523;01642 P001.0524;01646 P001.0525;02378 P001.0526;02480 P001.057\
    7;02980 P001.0528;02989 P001.0570;03495 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-17645233) 67108864, degreeTerms% "00426 1;0042\
    9 -1;01232 -1;01646 -1;02171 -1;02378 -1;02685 -1;02989 -1;03249 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00429 P001.0481;01232 P001.0580;01646 P001.0525;02171 P001.0532;02378 P001.0526;02685 P001.053\
    6;02989 P001.0570;03249 P001.0534;03495 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05104
end
end
end
