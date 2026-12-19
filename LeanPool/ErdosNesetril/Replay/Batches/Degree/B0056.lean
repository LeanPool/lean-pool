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
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.More
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P001
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P002
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedTerms
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008


public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P000
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Replay.Keys.P008
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P004
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P005
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000

public import LeanPool.ErdosNesetril.Replay.Keys.P000
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0056 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03584


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2953087) 33554432, degreeTerms% "04602 1;04604 \
    -1;16474 -1;16630 -1;17802 -2;17882 -2;21580 -1;21601 -1;22336 -2;22375 -2;22975 -4;23041 -4;2\
    3340 -2;23391 -2;23785 -1;23819 -1;23973 -2;24006 -2;24046 -1;24091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04604 P003.0967;16474 R000.0293;16630 R000.0241;17802 R000.0271;17882 R000.0242;17802 R000.028\
    6;17882 R000.0243;21580 R000.0272;21601 R000.0244;22336 R000.0294;22375 R000.0249;22975 R000.0\
    275;23041 R000.0250;22975 R000.0288;23041 R000.0251;23340 R000.0276;23391 R000.0252;22336 R000\
    .0295;22375 R000.0257;22975 R000.0279;23041 R000.0258;22975 R000.0290;23041 R000.0259;23340 R0\
    00.0280;23391 R000.0260;23785 R000.0296;23819 R000.0265;23973 R000.0283;24006 R000.0266;23973 \
    R000.0292;24006 R000.0267;24046 R000.0284;24091 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1104593) 67108864, degreeTerms% "04602 1;04603 \
    -1;21645 -1;21711 -1;22244 -2;22299 -2;22820 -1;22862 -1;22336 -1;22375 -1;22975 -2;23041 -2;2\
    3340 -1;23391 -1;23534 -1;23561 -1;23705 -2;23753 -2;23923 -1;23947 -1;23785 -1;23819 -1;2397\
    3 -2;24006 -2;24046 -1;24091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04603 R000.0297;21645 R000.0298;21711 R000.0245;22244 R000.0273;22299 R000.0246;22244 R000.028\
    7;22299 R000.0247;22820 R000.0274;22862 R000.0248;22336 R000.0294;22375 R000.0249;22975 R000.0\
    275;23041 R000.0250;22975 R000.0288;23041 R000.0251;23340 R000.0276;23391 R000.0252;23534 R000\
    .0299;23561 R000.0261;23705 R000.0281;23753 R000.0262;23705 R000.0291;23753 R000.0263;23923 R0\
    00.0282;23947 R000.0264;23785 R000.0296;23819 R000.0265;23973 R000.0283;24006 R000.0266;23973 \
    R000.0292;24006 R000.0267;24046 R000.0284;24091 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1104593) 67108864, degreeTerms% "04602 1;04603 \
    -1;21645 -1;21711 -1;22244 -2;22299 -2;22820 -1;22862 -1;22336 -1;22375 -1;22975 -2;23041 -2;2\
    3340 -1;23391 -1;23534 -1;23561 -1;23705 -2;23753 -2;23923 -1;23947 -1;23785 -1;23819 -1;2397\
    3 -2;24006 -2;24046 -1;24091 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-117431) 33554432, degreeTerms% "02176 1;02180 -\
    1;04612 -1;06563 -2;09013 -1;06765 -1;09290 -2;12191 -1;12364 -1;12636 -2;13414 -1;12959 -1;13\
    794 -2;14292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02180 P003.0966;04612 P003.0967;06563 P003.0968;06563 P003.0969;09013 P003.0970;06765 P003.097\
    1;09290 P003.0972;09290 P003.0973;12191 P003.0974;12364 P003.0975;12636 P003.0976;12636 P003.1\
    002;13414 P003.0978;12959 P003.0979;13794 P003.0980;13794 P003.0981;14292 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-63545) 16777216, degreeTerms% "02176 1;0217\
    9 -1;05295 -1;06563 -1;07495 -1;09013 -1;08781 -1;09290 -1;12071 -1;12191 -1;09844 -1;1263\
    6 -1;10992 -1;13414 -1;13591 -1;13794 -1;14016 -1;14292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02179 P003.1001;05295 P003.0983;06563 P003.0968;07495 P003.0984;09013 P003.0970;08781 P003.098\
    5;09290 P003.0972;12071 P003.0986;12191 P003.0974;09844 P003.0987;12636 P003.0976;10992 P003.0\
    988;13414 P003.0978;13591 P003.0989;13794 P003.0980;14016 P003.0990;14292 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-63545) 16777216, degreeTerms% "02176 1;0217\
    9 -1;05295 -1;06563 -1;07495 -1;09013 -1;08781 -1;09290 -1;12071 -1;12191 -1;09844 -1;1263\
    6 -1;10992 -1;13414 -1;13591 -1;13794 -1;14016 -1;14292 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (44535) 67108864, degreeTerms% "02176 1;02178 -1;\
    05879 -1;06765 -1;08781 -2;09290 -2;12071 -1;12191 -1;12817 -1;12959 -1;13591 -2;13794 -2;1401\
    6 -1;14292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02178 P003.0966;05879 P003.0995;06765 P003.0971;08781 P003.0985;09290 P003.0972;08781 P003.099\
    2;09290 P003.0973;12071 P003.0986;12191 P003.0974;12817 P003.0996;12959 P003.0979;13591 P003.0\
    989;13794 P003.0980;13591 P003.0994;13794 P003.0981;14016 P003.0990;14292 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02176 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3002535) 67108864, degreeTerms% "02176 1;02177 \
    -1;08553 -1;12364 -1;09844 -2;12636 -2;10992 -1;13414 -1;12817 -1;12959 -1;13591 -2;13794 -2;1\
    4016 -1;14292 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02177 P003.0966;08553 P003.0997;12364 P003.0975;09844 P003.0987;12636 P003.0976;09844 P003.099\
    3;12636 P003.1002;10992 P003.0988;13414 P003.0978;12817 P003.0996;12959 P003.0979;13591 P003.0\
    989;13794 P003.0980;13591 P003.0994;13794 P003.0981;14016 P003.0990;14292 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-13065) 67108864, degreeTerms% "04607 1;0461\
    2 -1;16160 -1;16602 -2;17839 -1;16633 -1;17884 -2;21602 -1;21713 -1;22302 -2;22865 -1;2237\
    9 -1;23046 -2;23395 -1;21724 -1;22308 -2;22870 -1;22384 -1;23053 -2;23401 -1;23564 -1;2375\
    7 -2;23950 -1;23824 -1;24010 -2;24092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04612 P003.0967;16160 R000.0237;16602 R000.0238;16602 R000.0239;17839 R000.0240;16633 R000.024\
    1;17884 R000.0242;17884 R000.0243;21602 R000.0244;21713 R000.0245;22302 R000.0246;22302 R000.0\
    247;22865 R000.0248;22379 R000.0249;23046 R000.0250;23046 R000.0251;23395 R000.0252;21724 R000\
    .0253;22308 R000.0254;22308 R000.0255;22870 R000.0256;22384 R000.0257;23053 R000.0258;23053 R0\
    00.0259;23401 R000.0260;23564 R000.0261;23757 R000.0262;23757 R000.0263;23950 R000.0264;23824 \
    R000.0265;24010 R000.0266;24010 R000.0267;24092 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-94233) 16777216, degreeTerms% "04607 1;0461\
    1 -1;16452 -1;16602 -1;17759 -1;17839 -1;17804 -1;17884 -1;21581 -1;21602 -1;22247 -1;2230\
    2 -1;22823 -1;22865 -1;22980 -1;23046 -1;23344 -1;23395 -1;22253 -1;22308 -1;22828 -1;2287\
    0 -1;22987 -1;23053 -1;23350 -1;23401 -1;23709 -1;23757 -1;23926 -1;23950 -1;23977 -1;2401\
    0 -1;24047 -1;24092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04611 R000.0300;16452 R000.0269;16602 R000.0238;17759 R000.0270;17839 R000.0240;17804 R000.027\
    1;17884 R000.0242;21581 R000.0272;21602 R000.0244;22247 R000.0273;22302 R000.0246;22823 R000.0\
    274;22865 R000.0248;22980 R000.0275;23046 R000.0250;23344 R000.0276;23395 R000.0252;22253 R000\
    .0277;22308 R000.0254;22828 R000.0278;22870 R000.0256;22987 R000.0279;23053 R000.0258;23350 R0\
    00.0280;23401 R000.0260;23709 R000.0281;23757 R000.0262;23926 R000.0282;23950 R000.0264;23977 \
    R000.0283;24010 R000.0266;24047 R000.0284;24092 R000.0268"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-94233) 16777216, degreeTerms% "04607 1;04611 -\
    1;16452 -1;16602 -1;17759 -1;17839 -1;17804 -1;17884 -1;21581 -1;21602 -1;22247 -1;22302 -1;22\
    823 -1;22865 -1;22980 -1;23046 -1;23344 -1;23395 -1;22253 -1;22308 -1;22828 -1;22870 -1;22987 \
    -1;23053 -1;23350 -1;23401 -1;23709 -1;23757 -1;23926 -1;23950 -1;23977 -1;24010 -1;24047 -1;2\
    4092 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1511873) 67108864, degreeTerms% "04607 1;0\
    4610 -1;16477 -1;16633 -1;17804 -2;17884 -2;21581 -1;21602 -1;22340 -1;22379 -1;22980 -2;2\
    3046 -2;23344 -1;23395 -1;22345 -1;22384 -1;22987 -2;23053 -2;23350 -1;23401 -1;23790 -1;2\
    3824 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04610 P003.0967;16477 R000.0293;16633 R000.0241;17804 R000.0271;17884 R000.0242;17804 R000.028\
    6;17884 R000.0243;21581 R000.0272;21602 R000.0244;22340 R000.0294;22379 R000.0249;22980 R000.0\
    275;23046 R000.0250;22980 R000.0288;23046 R000.0251;23344 R000.0276;23395 R000.0252;22345 R000\
    .0295;22384 R000.0257;22987 R000.0279;23053 R000.0258;22987 R000.0290;23053 R000.0259;23350 R0\
    00.0280;23401 R000.0260;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 \
    R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-76723) 8388608, degreeTerms% "04607 1;0460\
    9 -1;21647 -1;21713 -1;22247 -2;22302 -2;22823 -1;22865 -1;22340 -1;22379 -1;22980 -2;2304\
    6 -2;23344 -1;23395 -1;23537 -1;23564 -1;23709 -2;23757 -2;23926 -1;23950 -1;23790 -1;2382\
    4 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04609 P003.0967;21647 R000.0298;21713 R000.0245;22247 R000.0273;22302 R000.0246;22247 R000.028\
    7;22302 R000.0247;22823 R000.0274;22865 R000.0248;22340 R000.0294;22379 R000.0249;22980 R000.0\
    275;23046 R000.0250;22980 R000.0288;23046 R000.0251;23344 R000.0276;23395 R000.0252;23537 R000\
    .0299;23564 R000.0261;23709 R000.0281;23757 R000.0262;23709 R000.0291;23757 R000.0263;23926 R0\
    00.0282;23950 R000.0264;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 \
    R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04607 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1786967) 67108864, degreeTerms% "04607 1;0\
    4608 -1;21658 -1;21724 -1;22253 -2;22308 -2;22828 -1;22870 -1;22345 -1;22384 -1;22987 -2;2\
    3053 -2;23350 -1;23401 -1;23537 -1;23564 -1;23709 -2;23757 -2;23926 -1;23950 -1;23790 -1;2\
    3824 -1;23977 -2;24010 -2;24047 -1;24092 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04608 P003.0967;21658 R000.0301;21724 R000.0253;22253 R000.0277;22308 R000.0254;22253 R000.028\
    9;22308 R000.0255;22828 R000.0278;22870 R000.0256;22345 R000.0295;22384 R000.0257;22987 R000.0\
    279;23053 R000.0258;22987 R000.0290;23053 R000.0259;23350 R000.0280;23401 R000.0260;23537 R000\
    .0299;23564 R000.0261;23709 R000.0281;23757 R000.0262;23709 R000.0291;23757 R000.0263;23926 R0\
    00.0282;23950 R000.0264;23790 R000.0296;23824 R000.0265;23977 R000.0283;24010 R000.0266;23977 \
    R000.0292;24010 R000.0267;24047 R000.0284;24092 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.DegreeTransfer.More.x4Mask635At5
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-504637) 33554432, degreeTerms% "02196 1;02201 \
    -1;04619 -1;06570 -1;06584 -1;09027 -1;06753 -1;09283 -1;09297 -1;12197 -1;12371 -1;12727 -1;1\
    2734 -1;13457 -1;12953 -1;13787 -1;13801 -1;14299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02201 P003.0966;04619 P003.0967;06570 P003.0968;06584 P003.0969;09027 P003.0970;06753 P003.097\
    1;09283 P003.0972;09297 P003.0973;12197 P003.0974;12371 P003.0975;12727 P003.0976;12734 P003.0\
    977;13457 P003.0978;12953 P003.0979;13787 P003.0980;13801 P003.0981;14299 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-538591) 33554432, degreeTerms% "02196 1;02200 \
    -1;05330 -1;06570 -1;07556 -1;09027 -1;08774 -1;09283 -1;12078 -1;12197 -1;09970 -1;12727 -1;1\
    1061 -1;13457 -1;13584 -1;13787 -1;14023 -1;14299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02200 P003.0966;05330 P003.0983;06570 P003.0968;07556 P003.0984;09027 P003.0970;08774 P003.098\
    5;09283 P003.0972;12078 P003.0986;12197 P003.0974;09970 P003.0987;12727 P003.0976;11061 P003.0\
    988;13457 P003.0978;13584 P003.0989;13787 P003.0980;14023 P003.0990;14299 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03600


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7258167) 67108864, degreeTerms% "02196 1;02199 \
    -1;05400 -1;06584 -1;07556 -1;09027 -1;08795 -1;09297 -1;12078 -1;12197 -1;10019 -1;12734 -1;1\
    1061 -1;13457 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02199 P003.0966;05400 P003.0991;06584 P003.0969;07556 P003.0984;09027 P003.0970;08795 P003.099\
    2;09297 P003.0973;12078 P003.0986;12197 P003.0974;10019 P003.0993;12734 P003.0977;11061 P003.0\
    988;13457 P003.0978;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2049217) 33554432, degreeTerms% "02196 1;02198 \
    -1;05855 -1;06753 -1;08774 -1;09283 -1;08795 -1;09297 -1;12078 -1;12197 -1;12770 -1;12953 -1;1\
    3584 -1;13787 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02198 P003.0966;05855 P003.1006;06753 P003.0971;08774 P003.0985;09283 P003.0972;08795 P003.099\
    2;09297 P003.0973;12078 P003.0986;12197 P003.0974;12770 P003.1003;12953 P003.0979;13584 P003.0\
    989;13787 P003.0980;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02196 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-7744715) 67108864, degreeTerms% "02196 1;02197 \
    -1;08566 -1;12371 -1;09970 -1;12727 -1;10019 -1;12734 -1;11061 -1;13457 -1;12770 -1;12953 -1;1\
    3584 -1;13787 -1;13598 -1;13801 -1;14023 -1;14299 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02197 P003.0966;08566 P003.0997;12371 P003.0975;09970 P003.0987;12727 P003.0976;10019 P003.099\
    3;12734 P003.0977;11061 P003.0988;13457 P003.0978;12770 P003.1003;12953 P003.0979;13584 P003.0\
    989;13787 P003.0980;13598 P003.0994;13801 P003.0981;14023 P003.0990;14299 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-711899) 33554432, degreeTerms% "04613 1;04619 -\
    1;16161 -1;16603 -1;16605 -1;17841 -1;16631 -1;17883 -1;17885 -1;21603 -1;21714 -1;22303 -1;22\
    304 -1;22866 -1;22378 -1;23045 -1;23047 -1;23396 -1;21725 -1;22309 -1;22310 -1;22871 -1;22383 \
    -1;23052 -1;23054 -1;23402 -1;23565 -1;23758 -1;23759 -1;23951 -1;23823 -1;24009 -1;24011 -1;2\
    4093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04619 P003.0967;16161 R000.0237;16603 R000.0238;16605 R000.0239;17841 R000.0240;16631 R000.024\
    1;17883 R000.0242;17885 R000.0243;21603 R000.0244;21714 R000.0245;22303 R000.0246;22304 R000.0\
    247;22866 R000.0248;22378 R000.0249;23045 R000.0250;23047 R000.0251;23396 R000.0252;21725 R000\
    .0253;22309 R000.0254;22310 R000.0255;22871 R000.0256;22383 R000.0257;23052 R000.0258;23054 R0\
    00.0259;23402 R000.0260;23565 R000.0261;23758 R000.0262;23759 R000.0263;23951 R000.0264;23823 \
    R000.0265;24009 R000.0266;24011 R000.0267;24093 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (1695995) 67108864, degreeTerms% "04613 1;04618 -\
    1;16453 -1;16603 -1;17760 -1;17841 -1;17803 -1;17883 -1;21582 -1;21603 -1;22248 -1;22303 -1;22\
    824 -1;22866 -1;22979 -1;23045 -1;23345 -1;23396 -1;22254 -1;22309 -1;22829 -1;22871 -1;22986 \
    -1;23052 -1;23351 -1;23402 -1;23710 -1;23758 -1;23927 -1;23951 -1;23976 -1;24009 -1;24048 -1;2\
    4093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04618 P003.0967;16453 R000.0269;16603 R000.0238;17760 R000.0270;17841 R000.0240;17803 R000.027\
    1;17883 R000.0242;21582 R000.0272;21603 R000.0244;22248 R000.0273;22303 R000.0246;22824 R000.0\
    274;22866 R000.0248;22979 R000.0275;23045 R000.0250;23345 R000.0276;23396 R000.0252;22254 R000\
    .0277;22309 R000.0254;22829 R000.0278;22871 R000.0256;22986 R000.0279;23052 R000.0258;23351 R0\
    00.0280;23402 R000.0260;23710 R000.0281;23758 R000.0262;23927 R000.0282;23951 R000.0264;23976 \
    R000.0283;24009 R000.0266;24048 R000.0284;24093 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (951253) 67108864, degreeTerms% "04613 1;0461\
    7 -1;16455 -1;16605 -1;17760 -1;17841 -1;17806 -1;17885 -1;21582 -1;21603 -1;22249 -1;2230\
    4 -1;22824 -1;22866 -1;22981 -1;23047 -1;23345 -1;23396 -1;22255 -1;22310 -1;22829 -1;2287\
    1 -1;22988 -1;23054 -1;23351 -1;23402 -1;23711 -1;23759 -1;23927 -1;23951 -1;23978 -1;2401\
    1 -1;24048 -1;24093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04617 P003.0967;16455 R000.0285;16605 R000.0239;17760 R000.0270;17841 R000.0240;17806 R000.028\
    6;17885 R000.0243;21582 R000.0272;21603 R000.0244;22249 R000.0287;22304 R000.0247;22824 R000.0\
    274;22866 R000.0248;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;22255 R000\
    .0289;22310 R000.0255;22829 R000.0278;22871 R000.0256;22988 R000.0290;23054 R000.0259;23351 R0\
    00.0280;23402 R000.0260;23711 R000.0291;23759 R000.0263;23927 R000.0282;23951 R000.0264;23978 \
    R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-12773) 33554432, degreeTerms% "04613 1;0461\
    6 -1;16475 -1;16631 -1;17803 -1;17883 -1;17806 -1;17885 -1;21582 -1;21603 -1;22339 -1;2237\
    8 -1;22979 -1;23045 -1;22981 -1;23047 -1;23345 -1;23396 -1;22344 -1;22383 -1;22986 -1;2305\
    2 -1;22988 -1;23054 -1;23351 -1;23402 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;2401\
    1 -1;24048 -1;24093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04616 P003.0967;16475 R000.0293;16631 R000.0241;17803 R000.0271;17883 R000.0242;17806 R000.028\
    6;17885 R000.0243;21582 R000.0272;21603 R000.0244;22339 R000.0294;22378 R000.0249;22979 R000.0\
    275;23045 R000.0250;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;22344 R000\
    .0295;22383 R000.0257;22986 R000.0279;23052 R000.0258;22988 R000.0290;23054 R000.0259;23351 R0\
    00.0280;23402 R000.0260;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 \
    R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1588441) 33554432, degreeTerms% "04613 1;04\
    615 -1;21648 -1;21714 -1;22248 -1;22303 -1;22249 -1;22304 -1;22824 -1;22866 -1;22339 -1;22\
    378 -1;22979 -1;23045 -1;22981 -1;23047 -1;23345 -1;23396 -1;23538 -1;23565 -1;23710 -1;23\
    758 -1;23711 -1;23759 -1;23927 -1;23951 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;24\
    011 -1;24048 -1;24093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04615 P003.0967;21648 R000.0298;21714 R000.0245;22248 R000.0273;22303 R000.0246;22249 R000.028\
    7;22304 R000.0247;22824 R000.0274;22866 R000.0248;22339 R000.0294;22378 R000.0249;22979 R000.0\
    275;23045 R000.0250;22981 R000.0288;23047 R000.0251;23345 R000.0276;23396 R000.0252;23538 R000\
    .0299;23565 R000.0261;23710 R000.0281;23758 R000.0262;23711 R000.0291;23759 R000.0263;23927 R0\
    00.0282;23951 R000.0264;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 \
    R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04613 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (97325) 67108864, degreeTerms% "04613 1;0461\
    4 -1;21659 -1;21725 -1;22254 -1;22309 -1;22255 -1;22310 -1;22829 -1;22871 -1;22344 -1;2238\
    3 -1;22986 -1;23052 -1;22988 -1;23054 -1;23351 -1;23402 -1;23538 -1;23565 -1;23710 -1;2375\
    8 -1;23711 -1;23759 -1;23927 -1;23951 -1;23789 -1;23823 -1;23976 -1;24009 -1;23978 -1;2401\
    1 -1;24048 -1;24093 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04614 P003.0967;21659 R000.0301;21725 R000.0253;22254 R000.0277;22309 R000.0254;22255 R000.028\
    9;22310 R000.0255;22829 R000.0278;22871 R000.0256;22344 R000.0295;22383 R000.0257;22986 R000.0\
    279;23052 R000.0258;22988 R000.0290;23054 R000.0259;23351 R000.0280;23402 R000.0260;23538 R000\
    .0299;23565 R000.0261;23710 R000.0281;23758 R000.0262;23711 R000.0291;23759 R000.0263;23927 R0\
    00.0282;23951 R000.0264;23789 R000.0296;23823 R000.0265;23976 R000.0283;24009 R000.0266;23978 \
    R000.0292;24011 R000.0267;24048 R000.0284;24093 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.More.x4Mask635At5
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-52913) 4194304, degreeTerms% "00526 1;00527 -1;\
    02217 -1;02794 -2;03279 -1;03272 -1;03522 -2;03643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00527 P001.0478;02217 P002.0814;02794 P002.0778;02794 P002.0772;03279 P003.1007;03272 P002.078\
    1;03522 P002.0779;03522 P002.0774;03643 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (21373) 16777216, degreeTerms% "00526 1;0053\
    2 -1;01451 -1;02794 -1;01753 -1;03279 -1;02787 -1;03522 -1;03276 -1;03643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00532 P003.0998;01451 P002.0776;01753 P002.0909;02787 P002.0777;03276 P002.0771;02794 P002.077\
    8;03279 P003.1007;03522 P002.0779;03643 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (21373) 16777216, degreeTerms% "00526 1;0053\
    2 -1;01451 -1;02794 -1;01753 -1;03279 -1;02787 -1;03522 -1;03276 -1;03643 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00526 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-513459) 67108864, degreeTerms% "00526 1;00529 \
    -1;02207 -1;03272 -1;02787 -2;03522 -2;03276 -1;03643 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00529 P001.0478;02207 P002.0780;02787 P002.0777;02787 P002.0770;03276 P002.0771;03272 P002.078\
    1;03522 P002.0779;03522 P002.0774;03643 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-33843) 16777216, degreeTerms% "02213 1;02217 -\
    1;04624 -1;06591 -2;09033 -1;06810 -1;09324 -2;12203 -1;12427 -1;12590 -2;13392 -1;13029 -1;13\
    807 -2;14305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02217 P003.0966;04624 P003.0967;06591 P003.0968;06591 P003.0969;09033 P003.0970;06810 P003.097\
    1;09324 P003.0972;09324 P003.0973;12203 P003.0974;12427 P003.0975;12590 P003.0976;12590 P003.1\
    002;13392 R000.0303;13029 P003.0979;13807 P003.1008;13807 P003.1009;14305 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (12207) 33554432, degreeTerms% "02213 1;0221\
    6 -1;05267 -1;06591 -1;07477 -1;09033 -1;08844 -1;09324 -1;12088 -1;12203 -1;09802 -1;1259\
    0 -1;10973 -1;13392 -1;13604 -1;13807 -1;14029 -1;14305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02216 P003.1001;05267 P003.0983;06591 P003.0968;07477 P003.0984;09033 P003.0970;08844 P003.098\
    5;09324 P003.0972;12088 P003.0986;12203 P003.0974;09802 P003.0987;12590 P003.0976;10973 R000.0\
    304;13392 R000.0303;13604 P003.1010;13807 P003.1008;14029 P003.0990;14305 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (12207) 33554432, degreeTerms% "02213 1;0221\
    6 -1;05267 -1;06591 -1;07477 -1;09033 -1;08844 -1;09324 -1;12088 -1;12203 -1;09802 -1;1259\
    0 -1;10973 -1;13392 -1;13604 -1;13807 -1;14029 -1;14305 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03616


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (625537) 67108864, degreeTerms% "02213 1;0221\
    5 -1;05883 -1;06810 -1;08844 -2;09324 -2;12088 -1;12203 -1;12829 -1;13029 -1;13604 -2;1380\
    7 -2;14029 -1;14305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02215 P003.0966;05883 P003.1006;06810 P003.0971;08844 P003.0985;09324 P003.0972;08844 P003.099\
    2;09324 P003.0973;12088 P003.0986;12203 P003.0974;12829 P003.1003;13029 P003.0979;13604 P003.1\
    010;13807 P003.1008;13604 P003.1011;13807 P003.1009;14029 P003.0990;14305 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02213 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-143709) 16777216, degreeTerms% "02213 1;02214 -\
    1;08599 -1;12427 -1;09802 -2;12590 -2;10973 -1;13392 -1;12829 -1;13029 -1;13604 -2;13807 -2;14\
    029 -1;14305 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02214 P003.0966;08599 P003.0997;12427 P003.0975;09802 P003.0987;12590 P003.0976;09802 P003.099\
    3;12590 P003.1002;10973 R000.0304;13392 R000.0303;12829 P003.1003;13029 P003.0979;13604 P003.1\
    010;13807 P003.1008;13604 P003.1011;13807 P003.1009;14029 P003.0990;14305 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-53345) 16777216, degreeTerms% "04620 1;0462\
    4 -1;16162 -1;16606 -2;17842 -1;16640 -1;17889 -2;21604 -1;21729 -2;22320 -4;22881 -2;2239\
    5 -2;23073 -4;23417 -2;23570 -1;23770 -2;23952 -1;23836 -1;24012 -2;24094 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04624 P003.0967;16162 R000.0237;16606 R000.0238;16606 R000.0239;17842 R000.0240;16640 R000.024\
    1;17889 R000.0242;17889 R000.0243;21604 R000.0244;21729 R000.0245;22320 R000.0246;22320 R000.0\
    247;22881 R000.0248;22395 R000.0249;23073 R000.0250;23073 R000.0251;23417 R000.0252;21729 R000\
    .0253;22320 R000.0254;22320 R000.0255;22881 R000.0256;22395 R000.0257;23073 R000.0258;23073 R0\
    00.0259;23417 R000.0260;23570 R000.0261;23770 R000.0262;23770 R000.0263;23952 R000.0264;23836 \
    R000.0265;24012 R000.0305;24012 R000.0306;24094 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-101185) 67108864, degreeTerms% "04620 1;04623 -\
    1;16456 -1;16606 -1;17761 -1;17842 -1;17813 -1;17889 -1;21584 -1;21604 -1;22265 -2;22320 -2;22\
    839 -2;22881 -2;23007 -2;23073 -2;23366 -2;23417 -2;23722 -1;23770 -1;23928 -1;23952 -1;23979 \
    -1;24012 -1;24049 -1;24094 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04623 R000.0300;16456 R000.0269;16606 R000.0238;17761 R000.0270;17842 R000.0240;17813 R000.027\
    1;17889 R000.0242;21584 R000.0272;21604 R000.0244;22265 R000.0273;22320 R000.0246;22839 R000.0\
    274;22881 R000.0248;23007 R000.0275;23073 R000.0250;23366 R000.0276;23417 R000.0252;22265 R000\
    .0277;22320 R000.0254;22839 R000.0278;22881 R000.0256;23007 R000.0279;23073 R000.0258;23366 R0\
    00.0280;23417 R000.0260;23722 R000.0281;23770 R000.0262;23928 R000.0282;23952 R000.0264;23979 \
    R000.0307;24012 R000.0305;24049 R000.0284;24094 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-101185) 67108864, degreeTerms% "04620 1;04623 -\
    1;16456 -1;16606 -1;17761 -1;17842 -1;17813 -1;17889 -1;21584 -1;21604 -1;22265 -2;22320 -2;22\
    839 -2;22881 -2;23007 -2;23073 -2;23366 -2;23417 -2;23722 -1;23770 -1;23928 -1;23952 -1;23979 \
    -1;24012 -1;24049 -1;24094 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-740837) 67108864, degreeTerms% "04620 1;04622 -\
    1;16484 -1;16640 -1;17813 -2;17889 -2;21584 -1;21604 -1;22356 -2;22395 -2;23007 -4;23073 -4;23\
    366 -2;23417 -2;23802 -1;23836 -1;23979 -2;24012 -2;24049 -1;24094 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04622 P003.0967;16484 R000.0293;16640 R000.0241;17813 R000.0271;17889 R000.0242;17813 R000.028\
    6;17889 R000.0243;21584 R000.0272;21604 R000.0244;22356 R000.0294;22395 R000.0249;23007 R000.0\
    275;23073 R000.0250;23007 R000.0288;23073 R000.0251;23366 R000.0276;23417 R000.0252;22356 R000\
    .0295;22395 R000.0257;23007 R000.0279;23073 R000.0258;23007 R000.0290;23073 R000.0259;23366 R0\
    00.0280;23417 R000.0260;23802 R000.0296;23836 R000.0265;23979 R000.0307;24012 R000.0305;23979 \
    R000.0308;24012 R000.0306;24049 R000.0284;24094 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04620 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "04620 1;04621 -\
    1;21663 -1;21729 -1;22265 -2;22320 -2;22839 -1;22881 -1;22356 -1;22395 -1;23007 -2;23073 -2;23\
    366 -1;23417 -1;23543 -1;23570 -1;23722 -2;23770 -2;23928 -1;23952 -1;23802 -1;23836 -1;23979 \
    -2;24012 -2;24049 -1;24094 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04621 R000.0297;21663 R000.0298;21729 R000.0245;22265 R000.0273;22320 R000.0246;22265 R000.028\
    7;22320 R000.0247;22839 R000.0274;22881 R000.0248;22356 R000.0294;22395 R000.0249;23007 R000.0\
    275;23073 R000.0250;23007 R000.0288;23073 R000.0251;23366 R000.0276;23417 R000.0252;23543 R000\
    .0299;23570 R000.0261;23722 R000.0281;23770 R000.0262;23722 R000.0291;23770 R000.0263;23928 R0\
    00.0282;23952 R000.0264;23802 R000.0296;23836 R000.0265;23979 R000.0307;24012 R000.0305;23979 \
    R000.0308;24012 R000.0306;24049 R000.0284;24094 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "04620 1;04621 -\
    1;21663 -1;21729 -1;22265 -2;22320 -2;22839 -1;22881 -1;22356 -1;22395 -1;23007 -2;23073 -2;23\
    366 -1;23417 -1;23543 -1;23570 -1;23722 -2;23770 -2;23928 -1;23952 -1;23802 -1;23836 -1;23979 \
    -2;24012 -2;24049 -1;24094 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-864257) 8388608, degreeTerms% "00542 1;0054\
    3 -1;02238 -1;02849 -1;02891 -1;03312 -1;03211 -1;03550 -1;03563 -1;03667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00543 P001.0478;02238 P002.0814;02849 P002.0778;02891 P002.0772;03312 P003.1007;03211 P002.078\
    1;03550 P002.0779;03563 P002.0774;03667 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-653723) 67108864, degreeTerms% "00542 1;00562 -\
    1;01467 -1;02849 -1;01761 -1;03312 -1;02808 -1;03550 -1;03288 -1;03667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00562 P001.0478;01467 P002.0776;01761 P002.0909;02808 P002.0777;03288 P002.0771;02849 P002.077\
    8;03312 P003.1007;03550 P002.0779;03667 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-23305) 4194304, degreeTerms% "00542 1;0055\
    2 -1;01504 -1;02891 -1;01761 -1;03312 -1;02863 -1;03563 -1;03288 -1;03667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00552 P001.0478;01504 P002.0768;01761 P002.0909;02863 P002.0770;03288 P002.0771;02891 P002.077\
    2;03312 P003.1007;03563 P002.0774;03667 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00542 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-66159) 16777216, degreeTerms% "00542 1;00546 -\
    1;02091 -1;03211 -1;02808 -1;03550 -1;02863 -1;03563 -1;03288 -1;03667 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00546 P001.0478;02091 P002.0780;02808 P002.0777;02863 P002.0770;03288 P002.0771;03211 P002.078\
    1;03550 P002.0779;03563 P002.0774;03667 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (139503) 33554432, degreeTerms% "02233 1;02238 -\
    1;04630 -1;06598 -1;06612 -1;09047 -1;06792 -1;09310 -1;09337 -1;12216 -1;12433 -1;12611 -1;12\
    625 -1;13404 -1;13023 -1;13813 -1;13819 -1;14312 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02238 P003.0966;04630 P003.0967;06598 P003.0968;06612 P003.0969;09047 P003.0970;06792 P003.097\
    1;09310 P003.0972;09337 P003.0973;12216 P003.0974;12433 P003.0975;12611 P003.0976;12625 P003.1\
    002;13404 R000.0303;13023 P003.0979;13813 P003.1008;13819 P003.1009;14312 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (195783) 33554432, degreeTerms% "02233 1;02237 -\
    1;05274 -1;06598 -1;07489 -1;09047 -1;08816 -1;09310 -1;12095 -1;12216 -1;09823 -1;12611 -1;10\
    985 -1;13404 -1;13610 -1;13813 -1;14036 -1;14312 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02237 P003.0966;05274 P003.0983;06598 P003.0968;07489 P003.0984;09047 P003.0970;08816 P003.098\
    5;09310 P003.0972;12095 P003.0986;12216 P003.0974;09823 P003.0987;12611 P003.0976;10985 R000.0\
    304;13404 R000.0303;13610 P003.1010;13813 P003.1008;14036 P003.0990;14312 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-42571) 8388608, degreeTerms% "02233 1;0223\
    6 -1;05302 -1;06612 -1;07489 -1;09047 -1;08858 -1;09337 -1;12095 -1;12216 -1;09837 -1;1262\
    5 -1;10985 -1;13404 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02236 P003.0966;05302 P003.0991;06612 P003.0969;07489 P003.0984;09047 P003.0970;08858 P003.099\
    2;09337 P003.0973;12095 P003.0986;12216 P003.0974;09837 P003.0993;12625 P003.1002;10985 R000.0\
    304;13404 R000.0303;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-141183) 67108864, degreeTerms% "02233 1;02235 \
    -1;05862 -1;06792 -1;08816 -1;09310 -1;08858 -1;09337 -1;12095 -1;12216 -1;12793 -1;13023 -1;1\
    3610 -1;13813 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02235 P003.0966;05862 P003.1006;06792 P003.0971;08816 P003.0985;09310 P003.0972;08858 P003.099\
    2;09337 P003.0973;12095 P003.0986;12216 P003.0974;12793 P003.1003;13023 P003.0979;13610 P003.1\
    010;13813 P003.1008;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03632


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02233 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2693529) 67108864, degreeTerms% "02233 1;02234 \
    -1;08612 -1;12433 -1;09823 -1;12611 -1;09837 -1;12625 -1;10985 -1;13404 -1;12793 -1;13023 -1;1\
    3610 -1;13813 -1;13616 -1;13819 -1;14036 -1;14312 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02234 P003.0966;08612 P003.0997;12433 P003.0975;09823 P003.0987;12611 P003.0976;09837 P003.099\
    3;12625 P003.1002;10985 R000.0304;13404 R000.0303;12793 P003.1003;13023 P003.0979;13610 P003.1\
    010;13813 P003.1008;13616 P003.1011;13819 P003.1009;14036 P003.0990;14312 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-679053) 33554432, degreeTerms% "04625 1;04630 -\
    1;16163 -1;16607 -1;16609 -1;17844 -1;16637 -1;17887 -1;17891 -1;21606 -1;21730 -2;22321 -2;22\
    322 -2;22882 -2;22394 -2;23071 -2;23074 -2;23418 -2;23571 -1;23771 -1;23772 -1;23953 -1;23835 \
    -1;24013 -1;24014 -1;24095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04630 P003.0967;16163 R000.0237;16607 R000.0238;16609 R000.0239;17844 R000.0240;16637 R000.024\
    1;17887 R000.0242;17891 R000.0243;21606 R000.0244;21730 R000.0245;22321 R000.0246;22322 R000.0\
    247;22882 R000.0248;22394 R000.0249;23071 R000.0250;23074 R000.0251;23418 R000.0252;21730 R000\
    .0253;22321 R000.0254;22322 R000.0255;22882 R000.0256;22394 R000.0257;23071 R000.0258;23074 R0\
    00.0259;23418 R000.0260;23571 R000.0261;23771 R000.0262;23772 R000.0263;23953 R000.0264;23835 \
    R000.0265;24013 R000.0266;24014 R000.0306;24095 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-837945) 67108864, degreeTerms% "04625 1;04629 -\
    1;16457 -1;16607 -1;17762 -1;17844 -1;17809 -1;17887 -1;21585 -1;21606 -1;22266 -2;22321 -2;22\
    840 -2;22882 -2;23005 -2;23071 -2;23367 -2;23418 -2;23723 -1;23771 -1;23929 -1;23953 -1;23980 \
    -1;24013 -1;24050 -1;24095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04629 P003.0967;16457 R000.0269;16607 R000.0238;17762 R000.0270;17844 R000.0240;17809 R000.027\
    1;17887 R000.0242;21585 R000.0272;21606 R000.0244;22266 R000.0273;22321 R000.0246;22840 R000.0\
    274;22882 R000.0248;23005 R000.0275;23071 R000.0250;23367 R000.0276;23418 R000.0252;22266 R000\
    .0277;22321 R000.0254;22840 R000.0278;22882 R000.0256;23005 R000.0279;23071 R000.0258;23367 R0\
    00.0280;23418 R000.0260;23723 R000.0281;23771 R000.0262;23929 R000.0282;23953 R000.0264;23980 \
    R000.0283;24013 R000.0266;24050 R000.0284;24095 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (9011) 4194304, degreeTerms% "04625 1;04628 -1;16\
    459 -1;16609 -1;17762 -1;17844 -1;17815 -1;17891 -1;21585 -1;21606 -1;22267 -2;22322 -2;22840 \
    -2;22882 -2;23008 -2;23074 -2;23367 -2;23418 -2;23724 -1;23772 -1;23929 -1;23953 -1;23981 -1;2\
    4014 -1;24050 -1;24095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04628 P003.0967;16459 R000.0285;16609 R000.0239;17762 R000.0270;17844 R000.0240;17815 R000.028\
    6;17891 R000.0243;21585 R000.0272;21606 R000.0244;22267 R000.0287;22322 R000.0247;22840 R000.0\
    274;22882 R000.0248;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;22267 R000\
    .0289;22322 R000.0255;22840 R000.0278;22882 R000.0256;23008 R000.0290;23074 R000.0259;23367 R0\
    00.0280;23418 R000.0260;23724 R000.0291;23772 R000.0263;23929 R000.0282;23953 R000.0264;23981 \
    R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (679795) 67108864, degreeTerms% "04625 1;0462\
    7 -1;16481 -1;16637 -1;17809 -1;17887 -1;17815 -1;17891 -1;21585 -1;21606 -1;22355 -2;2239\
    4 -2;23005 -2;23071 -2;23008 -2;23074 -2;23367 -2;23418 -2;23801 -1;23835 -1;23980 -1;2401\
    3 -1;23981 -1;24014 -1;24050 -1;24095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04627 P003.0967;16481 R000.0293;16637 R000.0241;17809 R000.0271;17887 R000.0242;17815 R000.028\
    6;17891 R000.0243;21585 R000.0272;21606 R000.0244;22355 R000.0294;22394 R000.0249;23005 R000.0\
    275;23071 R000.0250;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;22355 R000\
    .0295;22394 R000.0257;23005 R000.0279;23071 R000.0258;23008 R000.0290;23074 R000.0259;23367 R0\
    00.0280;23418 R000.0260;23801 R000.0296;23835 R000.0265;23980 R000.0283;24013 R000.0266;23981 \
    R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04625 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1027781) 33554432, degreeTerms% "04625 1;04\
    626 -1;21664 -1;21730 -1;22266 -1;22321 -1;22267 -1;22322 -1;22840 -1;22882 -1;22355 -1;22\
    394 -1;23005 -1;23071 -1;23008 -1;23074 -1;23367 -1;23418 -1;23544 -1;23571 -1;23723 -1;23\
    771 -1;23724 -1;23772 -1;23929 -1;23953 -1;23801 -1;23835 -1;23980 -1;24013 -1;23981 -1;24\
    014 -1;24050 -1;24095 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04626 R000.0297;21664 R000.0298;21730 R000.0245;22266 R000.0273;22321 R000.0246;22267 R000.028\
    7;22322 R000.0247;22840 R000.0274;22882 R000.0248;22355 R000.0294;22394 R000.0249;23005 R000.0\
    275;23071 R000.0250;23008 R000.0288;23074 R000.0251;23367 R000.0276;23418 R000.0252;23544 R000\
    .0299;23571 R000.0261;23723 R000.0281;23771 R000.0262;23724 R000.0291;23772 R000.0263;23929 R0\
    00.0282;23953 R000.0264;23801 R000.0296;23835 R000.0265;23980 R000.0283;24013 R000.0266;23981 \
    R000.0308;24014 R000.0306;24050 R000.0284;24095 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1027781) 33554432, degreeTerms% "04625 1;04\
    626 -1;21664 -1;21730 -1;22266 -1;22321 -1;22267 -1;22322 -1;22840 -1;22882 -1;22355 -1;22\
    394 -1;23005 -1;23071 -1;23008 -1;23074 -1;23367 -1;23418 -1;23544 -1;23571 -1;23723 -1;23\
    771 -1;23724 -1;23772 -1;23929 -1;23953 -1;23801 -1;23835 -1;23980 -1;24013 -1;23981 -1;24\
    014 -1;24050 -1;24095 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1800057) 67108864, degreeTerms% "00577 1;00578 \
    -1;02259 -1;02938 -1;03064 -1;03469 -1;03103 -1;03526 -1;03605 -1;03704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00578 P001.0478;02259 P002.0814;02938 P002.0820;03064 P002.0772;03469 P003.1007;03103 P002.078\
    1;03526 P002.0813;03605 P002.0774;03704 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (407467) 33554432, degreeTerms% "00577 1;0059\
    7 -1;01525 -1;02938 -1;01777 -1;03469 -1;02790 -1;03526 -1;03337 -1;03704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00597 P001.0478;01525 P002.0776;01777 P002.0909;02790 P002.0817;03337 P002.0771;02938 P002.082\
    0;03469 P003.1007;03526 P002.0813;03704 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1597245) 33554432, degreeTerms% "00577 1;00587 \
    -1;01662 -1;03064 -1;01777 -1;03469 -1;03023 -1;03605 -1;03337 -1;03704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00587 P001.0478;01662 P002.0768;01777 P002.0909;03023 P002.0770;03337 P002.0771;03064 P002.077\
    2;03469 P003.1007;03605 P002.0774;03704 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00577 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-478097) 16777216, degreeTerms% "00577 1;00581 \
    -1;02033 -1;03103 -1;02790 -1;03526 -1;03023 -1;03605 -1;03337 -1;03704 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00581 P001.0478;02033 P002.0780;02790 P002.0817;03023 P002.0770;03337 P002.0771;03103 P002.078\
    1;03526 P002.0813;03605 P002.0774;03704 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-77193) 16777216, degreeTerms% "02254 1;02259 -\
    1;04636 -1;06619 -1;06654 -1;09081 -1;06772 -1;09303 -1;09351 -1;12228 -1;12439 -1;12714 -1;12\
    739 -1;13446 -1;13010 -1;13808 -1;13825 -1;14319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02259 P003.0966;04636 P003.0967;06619 P003.0968;06654 P003.0969;09081 P003.0970;06772 P003.097\
    1;09303 P003.0972;09351 P003.0973;12228 P003.0974;12439 P003.0975;12714 P003.0976;12739 P003.1\
    002;13446 R000.0303;13010 P003.0979;13808 P003.0980;13825 P003.1009;14319 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-786269) 67108864, degreeTerms% "02254 1;02258 \
    -1;05309 -1;06619 -1;07532 -1;09081 -1;08809 -1;09303 -1;12107 -1;12228 -1;09949 -1;12714 -1;1\
    1049 -1;13446 -1;13605 -1;13808 -1;14043 -1;14319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02258 P003.0966;05309 P003.0983;06619 P003.0968;07532 P003.0984;09081 P003.0970;08809 P003.098\
    5;09303 P003.0972;12107 P003.0986;12228 P003.0974;09949 P003.0987;12714 P003.0976;11049 R000.0\
    304;13446 R000.0303;13605 P003.0989;13808 P003.0980;14043 P003.0990;14319 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (23543) 4194304, degreeTerms% "02254 1;02257 -1;\
    05407 -1;06654 -1;07532 -1;09081 -1;08893 -1;09351 -1;12107 -1;12228 -1;10012 -1;12739 -1;1104\
    9 -1;13446 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02257 P003.0966;05407 P003.0991;06654 P003.0969;07532 P003.0984;09081 P003.0970;08893 P003.099\
    2;09351 P003.0973;12107 P003.0986;12228 P003.0974;10012 P003.0993;12739 P003.1002;11049 R000.0\
    304;13446 R000.0303;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (532565) 16777216, degreeTerms% "02254 1;02256 -\
    1;05826 -1;06772 -1;08809 -1;09303 -1;08893 -1;09351 -1;12107 -1;12228 -1;12750 -1;13010 -1;13\
    605 -1;13808 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02256 P003.0966;05826 P003.1006;06772 P003.0971;08809 P003.0985;09303 P003.0972;08893 P003.099\
    2;09351 P003.0973;12107 P003.0986;12228 P003.0974;12750 P003.1003;13010 P003.0979;13605 P003.0\
    989;13808 P003.0980;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02254 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-686255) 33554432, degreeTerms% "02254 1;02255 \
    -1;08646 -1;12439 -1;09949 -1;12714 -1;10012 -1;12739 -1;11049 -1;13446 -1;12750 -1;13010 -1;1\
    3605 -1;13808 -1;13622 -1;13825 -1;14043 -1;14319 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02255 P003.0966;08646 P003.0997;12439 P003.0975;09949 P003.0987;12714 P003.0976;10012 P003.099\
    3;12739 P003.1002;11049 R000.0304;13446 R000.0303;12750 P003.1003;13010 P003.0979;13605 P003.0\
    989;13808 P003.0980;13622 P003.1011;13825 P003.1009;14043 P003.0990;14319 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03632
end
end

/- ENReplay.Batches.Degree.B0057 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03648


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2408941) 67108864, degreeTerms% "04631 1;04636 \
    -1;16164 -1;16610 -1;16615 -1;17849 -1;16634 -1;17886 -1;17893 -1;21608 -1;21731 -2;22323 -2;2\
    2325 -2;22883 -2;22392 -2;23070 -2;23075 -2;23419 -2;23572 -1;23773 -1;23775 -1;23954 -1;2383\
    3 -1;24012 -1;24015 -1;24096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04636 P003.0967;16164 R000.0237;16610 R000.0238;16615 R000.0239;17849 R000.0240;16634 R000.024\
    1;17886 R000.0242;17893 R000.0243;21608 R000.0244;21731 R000.0245;22323 R000.0246;22325 R000.0\
    247;22883 R000.0248;22392 R000.0249;23070 R000.0250;23075 R000.0251;23419 R000.0252;21731 R000\
    .0253;22323 R000.0254;22325 R000.0255;22883 R000.0256;22392 R000.0257;23070 R000.0258;23075 R0\
    00.0259;23419 R000.0260;23572 R000.0261;23773 R000.0262;23775 R000.0263;23954 R000.0264;23833 \
    R000.0265;24012 R000.0266;24015 R000.0267;24096 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1505567) 33554432, degreeTerms% "04631 1;04635 -\
    1;16460 -1;16610 -1;17763 -1;17849 -1;17808 -1;17886 -1;21587 -1;21608 -1;22268 -2;22323 -2;22\
    841 -2;22883 -2;23004 -2;23070 -2;23368 -2;23419 -2;23725 -1;23773 -1;23930 -1;23954 -1;23979 \
    -1;24012 -1;24051 -1;24096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04635 P003.0967;16460 R000.0269;16610 R000.0238;17763 R000.0270;17849 R000.0240;17808 R000.027\
    1;17886 R000.0242;21587 R000.0272;21608 R000.0244;22268 R000.0273;22323 R000.0246;22841 R000.0\
    274;22883 R000.0248;23004 R000.0275;23070 R000.0250;23368 R000.0276;23419 R000.0252;22268 R000\
    .0277;22323 R000.0254;22841 R000.0278;22883 R000.0256;23004 R000.0279;23070 R000.0258;23368 R0\
    00.0280;23419 R000.0260;23725 R000.0281;23773 R000.0262;23930 R000.0282;23954 R000.0264;23979 \
    R000.0283;24012 R000.0266;24051 R000.0284;24096 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-464103) 67108864, degreeTerms% "04631 1;04634 -\
    1;16465 -1;16615 -1;17763 -1;17849 -1;17820 -1;17893 -1;21587 -1;21608 -1;22270 -2;22325 -2;22\
    841 -2;22883 -2;23009 -2;23075 -2;23368 -2;23419 -2;23727 -1;23775 -1;23930 -1;23954 -1;23982 \
    -1;24015 -1;24051 -1;24096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04634 P003.0967;16465 R000.0285;16615 R000.0239;17763 R000.0270;17849 R000.0240;17820 R000.028\
    6;17893 R000.0243;21587 R000.0272;21608 R000.0244;22270 R000.0287;22325 R000.0247;22841 R000.0\
    274;22883 R000.0248;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;22270 R000\
    .0289;22325 R000.0255;22841 R000.0278;22883 R000.0256;23009 R000.0290;23075 R000.0259;23368 R0\
    00.0280;23419 R000.0260;23727 R000.0291;23775 R000.0263;23930 R000.0282;23954 R000.0264;23982 \
    R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-71253) 67108864, degreeTerms% "04631 1;0463\
    3 -1;16478 -1;16634 -1;17808 -1;17886 -1;17820 -1;17893 -1;21587 -1;21608 -1;22353 -2;2239\
    2 -2;23004 -2;23070 -2;23009 -2;23075 -2;23368 -2;23419 -2;23799 -1;23833 -1;23979 -1;2401\
    2 -1;23982 -1;24015 -1;24051 -1;24096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04633 P003.0967;16478 R000.0293;16634 R000.0241;17808 R000.0271;17886 R000.0242;17820 R000.028\
    6;17893 R000.0243;21587 R000.0272;21608 R000.0244;22353 R000.0294;22392 R000.0249;23004 R000.0\
    275;23070 R000.0250;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;22353 R000\
    .0295;22392 R000.0257;23004 R000.0279;23070 R000.0258;23009 R000.0290;23075 R000.0259;23368 R0\
    00.0280;23419 R000.0260;23799 R000.0296;23833 R000.0265;23979 R000.0283;24012 R000.0266;23982 \
    R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04631 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-605939) 33554432, degreeTerms% "04631 1;04632 -\
    1;21665 -1;21731 -1;22268 -1;22323 -1;22270 -1;22325 -1;22841 -1;22883 -1;22353 -1;22392 -1;23\
    004 -1;23070 -1;23009 -1;23075 -1;23368 -1;23419 -1;23545 -1;23572 -1;23725 -1;23773 -1;23727 \
    -1;23775 -1;23930 -1;23954 -1;23799 -1;23833 -1;23979 -1;24012 -1;23982 -1;24015 -1;24051 -1;2\
    4096 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04632 R000.0297;21665 R000.0298;21731 R000.0245;22268 R000.0273;22323 R000.0246;22270 R000.028\
    7;22325 R000.0247;22841 R000.0274;22883 R000.0248;22353 R000.0294;22392 R000.0249;23004 R000.0\
    275;23070 R000.0250;23009 R000.0288;23075 R000.0251;23368 R000.0276;23419 R000.0252;23545 R000\
    .0299;23572 R000.0261;23725 R000.0281;23773 R000.0262;23727 R000.0291;23775 R000.0263;23930 R0\
    00.0282;23954 R000.0264;23799 R000.0296;23833 R000.0265;23979 R000.0283;24012 R000.0266;23982 \
    R000.0292;24015 R000.0267;24051 R000.0284;24096 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-605939) 33554432, degreeTerms% "04631 1;04632 -\
    1;21665 -1;21731 -1;22268 -1;22323 -1;22270 -1;22325 -1;22841 -1;22883 -1;22353 -1;22392 -1;23\
    004 -1;23070 -1;23009 -1;23075 -1;23368 -1;23419 -1;23545 -1;23572 -1;23725 -1;23773 -1;23727 \
    -1;23775 -1;23930 -1;23954 -1;23799 -1;23833 -1;23979 -1;24012 -1;23982 -1;24015 -1;24051 -1;2\
    4096 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-7903171) 67108864, degreeTerms% "00636 1;00637 \
    -1;02275 -1;03014 -2;03485 -1;03120 -1;03570 -2;03732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00637 P001.0478;02275 P002.0814;03014 P002.0820;03014 P002.0829;03485 P003.1007;03120 P002.078\
    1;03570 P002.0813;03570 P002.0822;03732 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-112237) 16777216, degreeTerms% "00636 1;00646 -\
    1;01583 -1;03014 -1;01809 -1;03485 -1;02866 -1;03570 -1;03395 -1;03732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00646 P003.0998;01583 P002.0776;01809 P002.0909;02866 P002.0817;03395 P002.0771;03014 P002.082\
    0;03485 P003.1007;03570 P002.0813;03732 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-112237) 16777216, degreeTerms% "00636 1;00646 -\
    1;01583 -1;03014 -1;01809 -1;03485 -1;02866 -1;03570 -1;03395 -1;03732 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00636 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4163399) 67108864, degreeTerms% "00636 1;00640 \
    -1;02054 -1;03120 -1;02866 -2;03570 -2;03395 -1;03732 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00640 P001.0478;02054 P002.0780;02866 P002.0817;02866 P002.0821;03395 P002.0771;03120 P002.078\
    1;03570 P002.0813;03570 P002.0822;03732 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-139463) 67108864, degreeTerms% "02271 1;02275 \
    -1;04641 -1;06633 -2;09087 -1;06778 -1;09317 -2;12234 -1;12444 -1;12721 -2;13452 -1;13016 -1;1\
    3820 -2;14325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02275 P003.0966;04641 P003.0967;06633 P003.0968;06633 P003.0969;09087 P003.0970;06778 P003.097\
    1;09317 P003.0972;09317 P003.0973;12234 P003.0974;12444 P003.0975;12721 P003.0976;12721 P003.1\
    002;13452 R000.0303;13016 P003.0979;13820 P003.0980;13820 P003.0981;14325 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (258055) 67108864, degreeTerms% "02271 1;02274 -\
    1;05337 -1;06633 -1;07545 -1;09087 -1;08830 -1;09317 -1;12119 -1;12234 -1;09963 -1;12721 -1;11\
    055 -1;13452 -1;13617 -1;13820 -1;14049 -1;14325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02274 P003.1001;05337 P003.0983;06633 P003.0968;07545 P003.0984;09087 P003.0970;08830 P003.098\
    5;09317 P003.0972;12119 P003.0986;12234 P003.0974;09963 P003.0987;12721 P003.0976;11055 R000.0\
    304;13452 R000.0303;13617 P003.0989;13820 P003.0980;14049 P003.0990;14325 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (258055) 67108864, degreeTerms% "02271 1;02274 -\
    1;05337 -1;06633 -1;07545 -1;09087 -1;08830 -1;09317 -1;12119 -1;12234 -1;09963 -1;12721 -1;11\
    055 -1;13452 -1;13617 -1;13820 -1;14049 -1;14325 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1668513) 67108864, degreeTerms% "02271 1;0\
    2273 -1;05832 -1;06778 -1;08830 -2;09317 -2;12119 -1;12234 -1;12756 -1;13016 -1;13617 -2;1\
    3820 -2;14049 -1;14325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02273 P003.0966;05832 P003.1006;06778 P003.0971;08830 P003.0985;09317 P003.0972;08830 P003.099\
    2;09317 P003.0973;12119 P003.0986;12234 P003.0974;12756 P003.1003;13016 P003.0979;13617 P003.0\
    989;13820 P003.0980;13617 P003.0994;13820 P003.0981;14049 P003.0990;14325 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02271 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3940109) 67108864, degreeTerms% "02271 1;0\
    2272 -1;08653 -1;12444 -1;09963 -2;12721 -2;11055 -1;13452 -1;12756 -1;13016 -1;13617 -2;1\
    3820 -2;14049 -1;14325 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02272 P003.0966;08653 P003.0997;12444 P003.0975;09963 P003.0987;12721 P003.0976;09963 P003.099\
    3;12721 P003.1002;11055 R000.0304;13452 R000.0303;12756 P003.1003;13016 P003.0979;13617 P003.0\
    989;13820 P003.0980;13617 P003.0994;13820 P003.0981;14049 P003.0990;14325 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-4425059) 67108864, degreeTerms% "04637 1;0\
    4641 -1;16165 -1;16612 -2;17850 -1;16635 -1;17888 -2;21609 -1;21732 -2;22324 -4;22884 -2;2\
    2393 -2;23072 -4;23420 -2;23573 -1;23774 -2;23955 -1;23834 -1;24014 -2;24097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04641 P003.0967;16165 R000.0237;16612 R000.0238;16612 R000.0239;17850 R000.0240;16635 R000.024\
    1;17888 R000.0242;17888 R000.0243;21609 R000.0244;21732 R000.0245;22324 R000.0246;22324 R000.0\
    247;22884 R000.0248;22393 R000.0249;23072 R000.0250;23072 R000.0251;23420 R000.0252;21732 R000\
    .0253;22324 R000.0254;22324 R000.0255;22884 R000.0256;22393 R000.0257;23072 R000.0258;23072 R0\
    00.0259;23420 R000.0260;23573 R000.0261;23774 R000.0262;23774 R000.0263;23955 R000.0264;23834 \
    R000.0265;24014 R000.0266;24014 R000.0267;24097 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03664


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1253479) 67108864, degreeTerms% "04637 1;04640 -\
    1;16462 -1;16612 -1;17765 -1;17850 -1;17811 -1;17888 -1;21589 -1;21609 -1;22269 -2;22324 -2;22\
    842 -2;22884 -2;23006 -2;23072 -2;23369 -2;23420 -2;23726 -1;23774 -1;23931 -1;23955 -1;23981 \
    -1;24014 -1;24052 -1;24097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04640 R000.0300;16462 R000.0269;16612 R000.0238;17765 R000.0270;17850 R000.0240;17811 R000.027\
    1;17888 R000.0242;21589 R000.0272;21609 R000.0244;22269 R000.0273;22324 R000.0246;22842 R000.0\
    274;22884 R000.0248;23006 R000.0275;23072 R000.0250;23369 R000.0276;23420 R000.0252;22269 R000\
    .0277;22324 R000.0254;22842 R000.0278;22884 R000.0256;23006 R000.0279;23072 R000.0258;23369 R0\
    00.0280;23420 R000.0260;23726 R000.0281;23774 R000.0262;23931 R000.0282;23955 R000.0264;23981 \
    R000.0283;24014 R000.0266;24052 R000.0284;24097 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (1253479) 67108864, degreeTerms% "04637 1;04640 -\
    1;16462 -1;16612 -1;17765 -1;17850 -1;17811 -1;17888 -1;21589 -1;21609 -1;22269 -2;22324 -2;22\
    842 -2;22884 -2;23006 -2;23072 -2;23369 -2;23420 -2;23726 -1;23774 -1;23931 -1;23955 -1;23981 \
    -1;24014 -1;24052 -1;24097 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2462221) 33554432, degreeTerms% "04637 1;04639 \
    -1;16479 -1;16635 -1;17811 -2;17888 -2;21589 -1;21609 -1;22354 -2;22393 -2;23006 -4;23072 -4;2\
    3369 -2;23420 -2;23800 -1;23834 -1;23981 -2;24014 -2;24052 -1;24097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04639 P003.0967;16479 R000.0293;16635 R000.0241;17811 R000.0271;17888 R000.0242;17811 R000.028\
    6;17888 R000.0243;21589 R000.0272;21609 R000.0244;22354 R000.0294;22393 R000.0249;23006 R000.0\
    275;23072 R000.0250;23006 R000.0288;23072 R000.0251;23369 R000.0276;23420 R000.0252;22354 R000\
    .0295;22393 R000.0257;23006 R000.0279;23072 R000.0258;23006 R000.0290;23072 R000.0259;23369 R0\
    00.0280;23420 R000.0260;23800 R000.0296;23834 R000.0265;23981 R000.0283;24014 R000.0266;23981 \
    R000.0292;24014 R000.0267;24052 R000.0284;24097 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04637 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-506815) 16777216, degreeTerms% "04637 1;04638 -\
    1;21666 -1;21732 -1;22269 -2;22324 -2;22842 -1;22884 -1;22354 -1;22393 -1;23006 -2;23072 -2;23\
    369 -1;23420 -1;23546 -1;23573 -1;23726 -2;23774 -2;23931 -1;23955 -1;23800 -1;23834 -1;23981 \
    -2;24014 -2;24052 -1;24097 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04638 R000.0297;21666 R000.0298;21732 R000.0245;22269 R000.0273;22324 R000.0246;22269 R000.028\
    7;22324 R000.0247;22842 R000.0274;22884 R000.0248;22354 R000.0294;22393 R000.0249;23006 R000.0\
    275;23072 R000.0250;23006 R000.0288;23072 R000.0251;23369 R000.0276;23420 R000.0252;23546 R000\
    .0299;23573 R000.0261;23726 R000.0281;23774 R000.0262;23726 R000.0291;23774 R000.0263;23931 R0\
    00.0282;23955 R000.0264;23800 R000.0296;23834 R000.0265;23981 R000.0283;24014 R000.0266;23981 \
    R000.0292;24014 R000.0267;24052 R000.0284;24097 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-506815) 16777216, degreeTerms% "04637 1;04638 -\
    1;21666 -1;21732 -1;22269 -2;22324 -2;22842 -1;22884 -1;22354 -1;22393 -1;23006 -2;23072 -2;23\
    369 -1;23420 -1;23546 -1;23573 -1;23726 -2;23774 -2;23931 -1;23955 -1;23800 -1;23834 -1;23981 \
    -2;24014 -2;24052 -1;24097 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-650699) 16777216, degreeTerms% "00687 1;00689 -\
    1;02291 -1;03284 -1;03355 -2;03651 -2;03717 -1;03765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00689 P001.0480;02291 P003.1012;03284 P000.0174;03355 P003.1013;03651 P000.0272;03355 P003.101\
    4;03651 P003.1015;03717 P003.1016;03765 P003.1017"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2207999) 67108864, degreeTerms% "00687 1;00692 \
    -1;02286 -1;03284 -1;03344 -2;03651 -2;03707 -1;03765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00692 P001.0480;02286 P003.1018;03284 P000.0174;03344 P003.1019;03651 P000.0272;03344 P003.102\
    0;03651 P003.1015;03707 P003.1021;03765 P003.1017"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00687 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-130937) 16777216, degreeTerms% "00687 1;00688 -\
    1;02397 -1;03355 -1;03344 -1;03651 -1;03513 -1;03717 -1;03707 -1;03765 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00688 P001.0602;02397 P003.1022;03344 P003.1019;03355 P003.1013;03651 P000.0272;03513 P003.102\
    3;03707 P003.1021;03717 P003.1016;03765 P003.1017"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-130937) 16777216, degreeTerms% "00687 1;00688 -\
    1;02397 -1;03355 -1;03344 -1;03651 -1;03513 -1;03717 -1;03707 -1;03765 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-821749) 33554432, degreeTerms% "02287 1;02291 -\
    1;04646 -1;06816 -1;06861 -2;09363 -2;09407 -1;12239 -1;12475 -1;13194 -1;13239 -2;14108 -2;14\
    176 -1;14424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02291 P003.1018;04646 P003.1024;06816 P003.1025;06861 P003.1026;09363 P003.1027;06861 P003.102\
    8;09363 P003.1029;09407 P003.1030;12239 P003.1031;12475 P003.1032;13194 P003.1033;13239 P003.1\
    034;14108 P003.1035;13239 P003.1036;14108 P003.1037;14176 P003.1038;14424 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-386271) 33554432, degreeTerms% "02287 1;02290 \
    -1;05887 -1;06816 -1;08914 -2;09363 -2;12142 -1;12239 -1;13033 -1;13194 -1;13832 -2;14108 -2;1\
    4332 -1;14424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02290 P003.1018;05887 P003.1060;06816 P003.1025;08914 P003.1041;09363 P003.1027;08914 P003.104\
    2;09363 P003.1029;12142 P003.1043;12239 P003.1031;13033 P003.1044;13194 P003.1033;13832 P003.1\
    045;14108 P003.1035;13832 P003.1046;14108 P003.1037;14332 P003.1047;14424 P003.1039"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-590895) 67108864, degreeTerms% "02287 1;02289 \
    -1;05911 -1;06861 -1;08914 -1;09363 -1;08975 -1;09407 -1;12142 -1;12239 -1;13061 -1;13239 -1;1\
    3832 -1;14108 -1;13900 -1;14176 -1;14332 -1;14424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02289 P003.1048;05911 P003.1049;06861 P003.1026;08914 P003.1041;09363 P003.1027;08975 P003.105\
    0;09407 P003.1030;12142 P003.1043;12239 P003.1031;13061 P003.1051;13239 P003.1034;13832 P003.1\
    045;14108 P003.1035;13900 P003.1052;14176 P003.1038;14332 P003.1047;14424 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-590895) 67108864, degreeTerms% "02287 1;02289 \
    -1;05911 -1;06861 -1;08914 -1;09363 -1;08975 -1;09407 -1;12142 -1;12239 -1;13061 -1;13239 -1;1\
    3832 -1;14108 -1;13900 -1;14176 -1;14332 -1;14424 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02287 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1031231) 67108864, degreeTerms% "02287 1;0\
    2288 -1;11986 -1;12475 -1;13033 -1;13194 -1;13061 -2;13239 -2;13832 -2;14108 -2;13900 -1;1\
    4176 -1;14332 -1;14424 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02288 P003.1018;11986 P003.1053;12475 P003.1032;13033 P003.1044;13194 P003.1033;13061 P003.105\
    1;13239 P003.1034;13832 P003.1045;14108 P003.1035;13061 P003.1054;13239 P003.1036;13832 P003.1\
    046;14108 P003.1037;13900 P003.1052;14176 P003.1038;14332 P003.1047;14424 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-189877) 4194304, degreeTerms% "04642 1;04646 -\
    1;16166 -1;16641 -1;16648 -2;17895 -2;17902 -1;21610 -1;21739 -2;22444 -2;22452 -4;23127 -4;23\
    138 -2;23455 -2;23595 -1;23879 -1;23886 -2;24061 -2;24071 -1;24117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04646 P003.1024;16166 R000.0309;16641 R000.0310;16648 R000.0311;17895 R000.0312;16648 R000.031\
    3;17895 R000.0314;17902 R000.0315;21610 R000.0316;21739 R000.0317;22444 R000.0318;22452 R000.0\
    319;23127 R001.0320;22452 R001.0321;23127 R001.0322;23138 R001.0323;23455 R001.0324;21739 R001\
    .0325;22444 R001.0326;22452 R001.0327;23127 R001.0328;22452 R001.0329;23127 R001.0330;23138 R0\
    01.0331;23455 R001.0332;23595 R001.0333;23879 R001.0334;23886 R001.0335;24061 R001.0336;23886 \
    R001.0337;24061 R001.0338;24071 R001.0339;24117 R001.0340"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-654755) 67108864, degreeTerms% "04642 1;04645 \
    -1;16485 -1;16641 -1;17823 -2;17895 -2;21593 -1;21610 -1;22396 -2;22444 -2;23076 -4;23127 -4;2\
    3421 -2;23455 -2;23837 -1;23879 -1;24016 -2;24061 -2;24098 -1;24117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04645 P003.1024;16485 R001.0341;16641 R000.0310;17823 R001.0342;17895 R000.0312;17823 R001.034\
    3;17895 R000.0314;21593 R001.0344;21610 R000.0316;22396 R001.0345;22444 R000.0318;23076 R001.0\
    346;23127 R001.0320;23076 R001.0347;23127 R001.0322;23421 R001.0348;23455 R001.0324;22396 R001\
    .0349;22444 R001.0326;23076 R001.0350;23127 R001.0328;23076 R001.0351;23127 R001.0330;23421 R0\
    01.0352;23455 R001.0332;23837 R001.0353;23879 R001.0334;24016 R001.0354;24061 R001.0336;24016 \
    R001.0355;24061 R001.0338;24098 R001.0356;24117 R001.0340"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03680


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-353413) 67108864, degreeTerms% "04642 1;04644 -\
    1;16491 -1;16648 -1;17823 -1;17895 -1;17832 -1;17902 -1;21593 -1;21610 -1;22404 -2;22452 -2;23\
    076 -2;23127 -2;23087 -2;23138 -2;23421 -2;23455 -2;23844 -1;23886 -1;24016 -1;24061 -1;24026 \
    -1;24071 -1;24098 -1;24117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04644 R001.0357;16491 R001.0358;16648 R000.0311;17823 R001.0342;17895 R000.0312;17832 R001.035\
    9;17902 R000.0315;21593 R001.0344;21610 R000.0316;22404 R001.0360;22452 R000.0319;23076 R001.0\
    346;23127 R001.0320;23087 R001.0361;23138 R001.0323;23421 R001.0348;23455 R001.0324;22404 R001\
    .0362;22452 R001.0327;23076 R001.0350;23127 R001.0328;23087 R001.0363;23138 R001.0331;23421 R0\
    01.0352;23455 R001.0332;23844 R001.0364;23886 R001.0335;24016 R001.0354;24061 R001.0336;24026 \
    R001.0365;24071 R001.0339;24098 R001.0356;24117 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-353413) 67108864, degreeTerms% "04642 1;04644 -\
    1;16491 -1;16648 -1;17823 -1;17895 -1;17832 -1;17902 -1;21593 -1;21610 -1;22404 -2;22452 -2;23\
    076 -2;23127 -2;23087 -2;23138 -2;23421 -2;23455 -2;23844 -1;23886 -1;24016 -1;24061 -1;24026 \
    -1;24071 -1;24098 -1;24117 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04642 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-325907) 33554432, degreeTerms% "04642 1;04643 -\
    1;21672 -1;21739 -1;22396 -1;22444 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -1;23138 -1;23\
    421 -1;23455 -1;23574 -1;23595 -1;23837 -1;23879 -1;23844 -2;23886 -2;24016 -2;24061 -2;24026 \
    -1;24071 -1;24098 -1;24117 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04643 R001.0366;21672 R001.0367;21739 R000.0317;22396 R001.0345;22444 R000.0318;22404 R001.036\
    0;22452 R000.0319;23076 R001.0346;23127 R001.0320;22404 R001.0368;22452 R001.0321;23076 R001.0\
    347;23127 R001.0322;23087 R001.0361;23138 R001.0323;23421 R001.0348;23455 R001.0324;23574 R001\
    .0369;23595 R001.0333;23837 R001.0353;23879 R001.0334;23844 R001.0364;23886 R001.0335;24016 R0\
    01.0354;24061 R001.0336;23844 R001.0370;23886 R001.0337;24016 R001.0355;24061 R001.0338;24026 \
    R001.0365;24071 R001.0339;24098 R001.0356;24117 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-325907) 33554432, degreeTerms% "04642 1;04643 -\
    1;21672 -1;21739 -1;22396 -1;22444 -1;22404 -2;22452 -2;23076 -2;23127 -2;23087 -1;23138 -1;23\
    421 -1;23455 -1;23574 -1;23595 -1;23837 -1;23879 -1;23844 -2;23886 -2;24016 -2;24061 -2;24026 \
    -1;24071 -1;24098 -1;24117 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-402453) 4194304, degreeTerms% "00713 1;0071\
    6 -1;02307 -1;03306 -2;03664 -1;03371 -1;03685 -2;03778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00716 P001.0480;02307 P003.1018;03306 P000.0174;03306 P003.1019;03664 P000.0272;03371 P003.102\
    0;03685 P003.1015;03685 P003.1021;03778 P003.1017"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1722221) 33554432, degreeTerms% "00713 1;00715 \
    -1;02338 -1;03306 -1;03402 -1;03664 -1;03452 -1;03685 -1;03735 -1;03778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00715 P003.1055;02338 P003.1012;03306 P000.0174;03402 P003.1013;03664 P000.0272;03452 P003.101\
    4;03685 P003.1015;03735 P003.1016;03778 P003.1017"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1722221) 33554432, degreeTerms% "00713 1;00715 \
    -1;02338 -1;03306 -1;03402 -1;03664 -1;03452 -1;03685 -1;03735 -1;03778 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00713 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2081017) 33554432, degreeTerms% "00713 1;00714 \
    -1;02414 -1;03371 -1;03452 -2;03685 -2;03735 -1;03778 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00714 P001.0480;02414 P003.1056;03371 P003.1020;03452 P003.1014;03685 P003.1015;03452 P003.102\
    3;03685 P003.1021;03735 P003.1016;03778 P003.1017"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1880815) 67108864, degreeTerms% "02303 1;02307 \
    -1;04651 -1;06823 -2;09368 -1;06867 -1;09375 -2;12244 -1;12480 -1;13201 -2;14114 -1;13245 -1;1\
    4121 -2;14430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02307 P003.1018;04651 P003.1024;06823 P003.1025;06823 P003.1026;09368 P003.1027;06867 P003.102\
    8;09375 P003.1029;09375 P003.1030;12244 P003.1031;12480 P003.1032;13201 P003.1033;13201 P003.1\
    034;14114 P003.1035;13245 P003.1036;14121 P003.1037;14121 P003.1038;14430 P003.1039"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-752551) 67108864, degreeTerms% "02303 1;02306 -\
    1;05894 -1;06823 -1;08920 -1;09368 -1;08927 -1;09375 -1;12148 -1;12244 -1;13040 -1;13201 -1;13\
    838 -1;14114 -1;13845 -1;14121 -1;14338 -1;14430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02306 P003.1057;05894 P003.1040;06823 P003.1025;08920 P003.1041;09368 P003.1027;08927 P003.104\
    2;09375 P003.1029;12148 P003.1043;12244 P003.1031;13040 P003.1058;13201 P003.1033;13838 P003.1\
    045;14114 P003.1035;13845 P003.1046;14121 P003.1037;14338 P003.1047;14430 P003.1039"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-752551) 67108864, degreeTerms% "02303 1;02306 \
    -1;05894 -1;06823 -1;08920 -1;09368 -1;08927 -1;09375 -1;12148 -1;12244 -1;13040 -1;13201 -1;1\
    3838 -1;14114 -1;13845 -1;14121 -1;14338 -1;14430 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-266621) 33554432, degreeTerms% "02303 1;02305 \
    -1;05917 -1;06867 -1;08927 -2;09375 -2;12148 -1;12244 -1;13067 -1;13245 -1;13845 -2;14121 -2;1\
    4338 -1;14430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02305 P003.1018;05917 P003.1059;06867 P003.1028;08927 P003.1042;09375 P003.1029;08927 P003.105\
    0;09375 P003.1030;12148 P003.1043;12244 P003.1031;13067 P003.1054;13245 P003.1036;13845 P003.1\
    046;14121 P003.1037;13845 P003.1052;14121 P003.1038;14338 P003.1047;14430 P003.1039"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02303 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-630821) 33554432, degreeTerms% "02303 1;02304 \
    -1;11992 -1;12480 -1;13040 -2;13201 -2;13838 -1;14114 -1;13067 -1;13245 -1;13845 -2;14121 -2;1\
    4338 -1;14430 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02304 P003.1018;11992 P003.1053;12480 P003.1032;13040 P003.1058;13201 P003.1033;13040 P003.105\
    1;13201 P003.1034;13838 P003.1045;14114 P003.1035;13067 P003.1054;13245 P003.1036;13845 P003.1\
    046;14121 P003.1037;13845 P003.1052;14121 P003.1038;14338 P003.1047;14430 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1613183) 67108864, degreeTerms% "04647 1;0\
    4651 -1;16167 -1;16642 -2;17896 -1;16649 -1;17897 -2;21611 -1;21740 -2;22445 -4;23128 -2;2\
    2453 -2;23129 -4;23456 -2;23596 -1;23880 -2;24062 -1;23887 -1;24063 -2;24118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04651 P003.1024;16167 R000.0309;16642 R000.0310;16642 R000.0311;17896 R000.0312;16649 R000.031\
    3;17897 R000.0314;17897 R000.0315;21611 R000.0316;21740 R000.0317;22445 R000.0318;22445 R000.0\
    319;23128 R001.0320;22453 R001.0321;23129 R001.0322;23129 R001.0323;23456 R001.0324;21740 R001\
    .0325;22445 R001.0326;22445 R001.0327;23128 R001.0328;22453 R001.0329;23129 R001.0330;23129 R0\
    01.0331;23456 R001.0332;23596 R001.0333;23880 R001.0334;23880 R001.0335;24062 R001.0336;23887 \
    R001.0337;24063 R001.0338;24063 R001.0339;24118 R001.0340"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (230141) 67108864, degreeTerms% "04647 1;04650 -\
    1;16486 -1;16642 -1;17824 -1;17896 -1;17825 -1;17897 -1;21594 -1;21611 -1;22397 -2;22445 -2;23\
    077 -2;23128 -2;23078 -2;23129 -2;23422 -2;23456 -2;23838 -1;23880 -1;24017 -1;24062 -1;24018 \
    -1;24063 -1;24099 -1;24118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04650 R001.0371;16486 R001.0341;16642 R000.0310;17824 R001.0342;17896 R000.0312;17825 R001.034\
    3;17897 R000.0314;21594 R001.0344;21611 R000.0316;22397 R001.0345;22445 R000.0318;23077 R001.0\
    346;23128 R001.0320;23078 R001.0347;23129 R001.0322;23422 R001.0348;23456 R001.0324;22397 R001\
    .0349;22445 R001.0326;23077 R001.0350;23128 R001.0328;23078 R001.0351;23129 R001.0330;23422 R0\
    01.0352;23456 R001.0332;23838 R001.0353;23880 R001.0334;24017 R001.0354;24062 R001.0336;24018 \
    R001.0355;24063 R001.0338;24099 R001.0356;24118 R001.0340"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (230141) 67108864, degreeTerms% "04647 1;04650 -\
    1;16486 -1;16642 -1;17824 -1;17896 -1;17825 -1;17897 -1;21594 -1;21611 -1;22397 -2;22445 -2;23\
    077 -2;23128 -2;23078 -2;23129 -2;23422 -2;23456 -2;23838 -1;23880 -1;24017 -1;24062 -1;24018 \
    -1;24063 -1;24099 -1;24118 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03696


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-562511) 67108864, degreeTerms% "04647 1;04649 -\
    1;16492 -1;16649 -1;17825 -2;17897 -2;21594 -1;21611 -1;22405 -2;22453 -2;23078 -4;23129 -4;23\
    422 -2;23456 -2;23845 -1;23887 -1;24018 -2;24063 -2;24099 -1;24118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04649 P003.1024;16492 R001.0372;16649 R000.0313;17825 R001.0343;17897 R000.0314;17825 R001.035\
    9;17897 R000.0315;21594 R001.0344;21611 R000.0316;22405 R001.0368;22453 R001.0321;23078 R001.0\
    347;23129 R001.0322;23078 R001.0361;23129 R001.0323;23422 R001.0348;23456 R001.0324;22405 R001\
    .0373;22453 R001.0329;23078 R001.0351;23129 R001.0330;23078 R001.0363;23129 R001.0331;23422 R0\
    01.0352;23456 R001.0332;23845 R001.0370;23887 R001.0337;24018 R001.0355;24063 R001.0338;24018 \
    R001.0365;24063 R001.0339;24099 R001.0356;24118 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04647 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-879289) 67108864, degreeTerms% "04647 1;04648 -\
    1;21673 -1;21740 -1;22397 -2;22445 -2;23077 -1;23128 -1;22405 -1;22453 -1;23078 -2;23129 -2;23\
    422 -1;23456 -1;23575 -1;23596 -1;23838 -2;23880 -2;24017 -1;24062 -1;23845 -1;23887 -1;24018 \
    -2;24063 -2;24099 -1;24118 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04648 R001.0366;21673 R001.0367;21740 R000.0317;22397 R001.0345;22445 R000.0318;22397 R001.036\
    0;22445 R000.0319;23077 R001.0346;23128 R001.0320;22405 R001.0368;22453 R001.0321;23078 R001.0\
    347;23129 R001.0322;23078 R001.0361;23129 R001.0323;23422 R001.0348;23456 R001.0324;23575 R001\
    .0369;23596 R001.0333;23838 R001.0353;23880 R001.0334;23838 R001.0364;23880 R001.0335;24017 R0\
    01.0354;24062 R001.0336;23845 R001.0370;23887 R001.0337;24018 R001.0355;24063 R001.0338;24018 \
    R001.0365;24063 R001.0339;24099 R001.0356;24118 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-879289) 67108864, degreeTerms% "04647 1;04648 -\
    1;21673 -1;21740 -1;22397 -2;22445 -2;23077 -1;23128 -1;22405 -1;22453 -1;23078 -2;23129 -2;23\
    422 -1;23456 -1;23575 -1;23596 -1;23838 -2;23880 -2;24017 -1;24062 -1;23845 -1;23887 -1;24018 \
    -2;24063 -2;24099 -1;24118 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1038809) 67108864, degreeTerms% "02319 1;02323 \
    -1;04657 -1;06835 -1;06881 -2;09381 -2;09418 -1;12249 -1;12455 -1;13207 -1;13252 -2;14128 -2;1\
    4182 -1;14436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02323 P003.1018;04657 P003.1024;06835 P003.1025;06881 P003.1026;09381 P003.1027;06881 P003.102\
    8;09381 P003.1029;09418 P003.1030;12249 P003.1031;12455 P003.1032;13207 P003.1033;13252 P003.1\
    034;14128 P003.1035;13252 P003.1036;14128 P003.1037;14182 P003.1038;14436 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1123551) 67108864, degreeTerms% "02319 1;02322 \
    -1;05900 -1;06835 -1;08934 -2;09381 -2;12154 -1;12249 -1;13046 -1;13207 -1;13852 -2;14128 -2;1\
    4344 -1;14436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02322 P003.1018;05900 P003.1040;06835 P003.1025;08934 P003.1041;09381 P003.1027;08934 P003.104\
    2;09381 P003.1029;12154 P003.1043;12249 P003.1031;13046 P003.1058;13207 P003.1033;13852 P003.1\
    045;14128 P003.1035;13852 P003.1046;14128 P003.1037;14344 P003.1047;14436 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-747441) 33554432, degreeTerms% "02319 1;02321 -\
    1;05924 -1;06881 -1;08934 -1;09381 -1;08981 -1;09418 -1;12154 -1;12249 -1;13074 -1;13252 -1;13\
    852 -1;14128 -1;13906 -1;14182 -1;14344 -1;14436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02321 P003.1048;05924 P003.1049;06881 P003.1026;08934 P003.1041;09381 P003.1027;08981 P003.105\
    0;09418 P003.1030;12154 P003.1043;12249 P003.1031;13074 P003.1051;13252 P003.1034;13852 P003.1\
    045;14128 P003.1035;13906 P003.1052;14182 P003.1038;14344 P003.1047;14436 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-747441) 33554432, degreeTerms% "02319 1;02321 -\
    1;05924 -1;06881 -1;08934 -1;09381 -1;08981 -1;09418 -1;12154 -1;12249 -1;13074 -1;13252 -1;13\
    852 -1;14128 -1;13906 -1;14182 -1;14344 -1;14436 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02319 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1037815) 67108864, degreeTerms% "02319 1;02320 \
    -1;11957 -1;12455 -1;13046 -1;13207 -1;13074 -2;13252 -2;13852 -2;14128 -2;13906 -1;14182 -1;1\
    4344 -1;14436 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02320 P003.1018;11957 P003.1053;12455 P003.1032;13046 P003.1058;13207 P003.1033;13074 P003.105\
    1;13252 P003.1034;13852 P003.1045;14128 P003.1035;13074 P003.1054;13252 P003.1036;13852 P003.1\
    046;14128 P003.1037;13906 P003.1052;14182 P003.1038;14344 P003.1047;14436 P003.1039"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-256291) 16777216, degreeTerms% "04652 1;04657 -\
    1;16168 -1;16644 -1;16651 -2;17898 -2;17904 -1;21612 -1;21734 -1;22446 -1;22454 -2;23130 -2;23\
    139 -1;23457 -1;21741 -1;22447 -1;22455 -2;23131 -2;23140 -1;23458 -1;23597 -1;23881 -1;23888 \
    -2;24064 -2;24072 -1;24119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04657 P003.1024;16168 R000.0309;16644 R000.0310;16651 R000.0311;17898 R000.0312;16651 R000.031\
    3;17898 R000.0314;17904 R000.0315;21612 R000.0316;21734 R000.0317;22446 R000.0318;22454 R000.0\
    319;23130 R001.0320;22454 R001.0321;23130 R001.0322;23139 R001.0323;23457 R001.0324;21741 R001\
    .0325;22447 R001.0326;22455 R001.0327;23131 R001.0328;22455 R001.0329;23131 R001.0330;23140 R0\
    01.0331;23458 R001.0332;23597 R001.0333;23881 R001.0334;23888 R001.0335;24064 R001.0336;23888 \
    R001.0337;24064 R001.0338;24072 R001.0339;24119 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (132495) 33554432, degreeTerms% "04652 1;0465\
    6 -1;16487 -1;16644 -1;17826 -2;17898 -2;21595 -1;21612 -1;22398 -1;22446 -1;23079 -2;2313\
    0 -2;23423 -1;23457 -1;22399 -1;22447 -1;23080 -2;23131 -2;23424 -1;23458 -1;23839 -1;2388\
    1 -1;24019 -2;24064 -2;24100 -1;24119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04656 P003.1024;16487 R001.0341;16644 R000.0310;17826 R001.0342;17898 R000.0312;17826 R001.034\
    3;17898 R000.0314;21595 R001.0344;21612 R000.0316;22398 R001.0345;22446 R000.0318;23079 R001.0\
    346;23130 R001.0320;23079 R001.0347;23130 R001.0322;23423 R001.0348;23457 R001.0324;22399 R001\
    .0349;22447 R001.0326;23080 R001.0350;23131 R001.0328;23080 R001.0351;23131 R001.0330;23424 R0\
    01.0352;23458 R001.0332;23839 R001.0353;23881 R001.0334;24019 R001.0354;24064 R001.0336;24019 \
    R001.0355;24064 R001.0338;24100 R001.0356;24119 R001.0340"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (186133) 67108864, degreeTerms% "04652 1;04655 -\
    1;16493 -1;16651 -1;17826 -1;17898 -1;17833 -1;17904 -1;21595 -1;21612 -1;22406 -1;22454 -1;23\
    079 -1;23130 -1;23088 -1;23139 -1;23423 -1;23457 -1;22407 -1;22455 -1;23080 -1;23131 -1;23089 \
    -1;23140 -1;23424 -1;23458 -1;23846 -1;23888 -1;24019 -1;24064 -1;24027 -1;24072 -1;24100 -1;2\
    4119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04655 R001.0357;16493 R001.0358;16651 R000.0311;17826 R001.0342;17898 R000.0312;17833 R001.035\
    9;17904 R000.0315;21595 R001.0344;21612 R000.0316;22406 R001.0360;22454 R000.0319;23079 R001.0\
    346;23130 R001.0320;23088 R001.0361;23139 R001.0323;23423 R001.0348;23457 R001.0324;22407 R001\
    .0362;22455 R001.0327;23080 R001.0350;23131 R001.0328;23089 R001.0363;23140 R001.0331;23424 R0\
    01.0352;23458 R001.0332;23846 R001.0364;23888 R001.0335;24019 R001.0354;24064 R001.0336;24027 \
    R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (186133) 67108864, degreeTerms% "04652 1;04655 -\
    1;16493 -1;16651 -1;17826 -1;17898 -1;17833 -1;17904 -1;21595 -1;21612 -1;22406 -1;22454 -1;23\
    079 -1;23130 -1;23088 -1;23139 -1;23423 -1;23457 -1;22407 -1;22455 -1;23080 -1;23131 -1;23089 \
    -1;23140 -1;23424 -1;23458 -1;23846 -1;23888 -1;24019 -1;24064 -1;24027 -1;24072 -1;24100 -1;2\
    4119 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-104911) 67108864, degreeTerms% "04652 1;04654 \
    -1;21668 -1;21734 -1;22398 -1;22446 -1;22406 -2;22454 -2;23079 -2;23130 -2;23088 -1;23139 -1;2\
    3423 -1;23457 -1;23576 -1;23597 -1;23839 -1;23881 -1;23846 -2;23888 -2;24019 -2;24064 -2;2402\
    7 -1;24072 -1;24100 -1;24119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04654 P003.1024;21668 R001.0367;21734 R000.0317;22398 R001.0345;22446 R000.0318;22406 R001.036\
    0;22454 R000.0319;23079 R001.0346;23130 R001.0320;22406 R001.0368;22454 R001.0321;23079 R001.0\
    347;23130 R001.0322;23088 R001.0361;23139 R001.0323;23423 R001.0348;23457 R001.0324;23576 R001\
    .0369;23597 R001.0333;23839 R001.0353;23881 R001.0334;23846 R001.0364;23888 R001.0335;24019 R0\
    01.0354;24064 R001.0336;23846 R001.0370;23888 R001.0337;24019 R001.0355;24064 R001.0338;24027 \
    R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04652 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (28531) 33554432, degreeTerms% "04652 1;0465\
    3 -1;21674 -1;21741 -1;22399 -1;22447 -1;22407 -2;22455 -2;23080 -2;23131 -2;23089 -1;2314\
    0 -1;23424 -1;23458 -1;23576 -1;23597 -1;23839 -1;23881 -1;23846 -2;23888 -2;24019 -2;2406\
    4 -2;24027 -1;24072 -1;24100 -1;24119 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04653 P003.1024;21674 R001.0374;21741 R001.0325;22399 R001.0349;22447 R001.0326;22407 R001.036\
    2;22455 R001.0327;23080 R001.0350;23131 R001.0328;22407 R001.0373;22455 R001.0329;23080 R001.0\
    351;23131 R001.0330;23089 R001.0363;23140 R001.0331;23424 R001.0352;23458 R001.0332;23576 R001\
    .0369;23597 R001.0333;23839 R001.0353;23881 R001.0334;23846 R001.0364;23888 R001.0335;24019 R0\
    01.0354;24064 R001.0336;23846 R001.0370;23888 R001.0337;24019 R001.0355;24064 R001.0338;24027 \
    R001.0365;24072 R001.0339;24100 R001.0356;24119 R001.0340"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-2681895) 67108864, degreeTerms% "00700 1;0070\
    2 -1;02344 -1;03300 -1;03407 -1;03659 -1;03463 -1;03679 -1;03744 -1;03773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00702 P001.0480;02344 P003.1022;03300 P003.1019;03407 P003.1013;03659 P000.0272;03463 P003.102\
    3;03679 P003.1021;03744 P003.1016;03773 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-767391) 67108864, degreeTerms% "00700 1;00711 \
    -1;02301 -1;03300 -1;03295 -1;03659 -1;03361 -1;03679 -1;03670 -1;03773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00711 P001.0480;02301 P003.1018;03295 P000.0174;03300 P003.1019;03659 P000.0272;03361 P003.102\
    0;03670 P003.1015;03679 P003.1021;03773 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03696
end
end

/- ENReplay.Batches.Degree.B0058 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03712


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-369031) 16777216, degreeTerms% "00700 1;00705 -\
    1;02333 -1;03407 -1;03295 -1;03659 -1;03448 -1;03744 -1;03670 -1;03773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00705 P001.0480;02333 P003.1012;03295 P000.0174;03407 P003.1013;03659 P000.0272;03448 P003.101\
    4;03670 P003.1015;03744 P003.1016;03773 P003.1017"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00700 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2651513) 67108864, degreeTerms% "00700 1;00701 \
    -1;02409 -1;03463 -1;03361 -1;03679 -1;03448 -1;03744 -1;03670 -1;03773 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00701 P001.0480;02409 P003.1056;03361 P003.1020;03448 P003.1014;03670 P003.1015;03463 P003.102\
    3;03679 P003.1021;03744 P003.1016;03773 P003.1017"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1030363) 67108864, degreeTerms% "02339 1;02344 \
    -1;04663 -1;06842 -1;06888 -1;09387 -1;06909 -1;09394 -1;09431 -1;12255 -1;12491 -1;13226 -1;1\
    3273 -1;14156 -1;13287 -1;14163 -1;14208 -1;14459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02344 P003.1018;04663 P003.1024;06842 P003.1025;06888 P003.1026;09387 P003.1027;06909 P003.102\
    8;09394 P003.1029;09431 P003.1030;12255 P003.1031;12491 P003.1032;13226 P003.1033;13273 P003.1\
    034;14156 P003.1035;13287 P003.1036;14163 P003.1037;14208 P003.1038;14459 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-106203) 67108864, degreeTerms% "02339 1;02343 -\
    1;05893 -1;06842 -1;08941 -1;09387 -1;08948 -1;09394 -1;12161 -1;12255 -1;13038 -1;13226 -1;13\
    880 -1;14156 -1;13887 -1;14163 -1;14367 -1;14459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02343 P003.1018;05893 P003.1060;06842 P003.1025;08941 P003.1041;09387 P003.1027;08948 P003.104\
    2;09394 P003.1029;12161 P003.1043;12255 P003.1031;13038 P003.1044;13226 P003.1033;13880 P003.1\
    045;14156 P003.1035;13887 P003.1046;14163 P003.1037;14367 P003.1047;14459 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (43137) 33554432, degreeTerms% "02339 1;02342 -1;\
    05929 -1;06888 -1;08941 -1;09387 -1;08994 -1;09431 -1;12161 -1;12255 -1;13093 -1;13273 -1;1388\
    0 -1;14156 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02342 P003.1018;05929 P003.1072;06888 P003.1026;08941 P003.1041;09387 P003.1027;08994 P003.105\
    0;09431 P003.1030;12161 P003.1043;12255 P003.1031;13093 P003.1061;13273 P003.1034;13880 P003.1\
    045;14156 P003.1035;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-57721) 33554432, degreeTerms% "02339 1;0234\
    1 -1;05947 -1;06909 -1;08948 -1;09394 -1;08994 -1;09431 -1;12161 -1;12255 -1;13104 -1;1328\
    7 -1;13887 -1;14163 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02341 P003.1018;05947 P003.1059;06909 P003.1028;08948 P003.1042;09394 P003.1029;08994 P003.105\
    0;09431 P003.1030;12161 P003.1043;12255 P003.1031;13104 P003.1054;13287 P003.1036;13887 P003.1\
    046;14163 P003.1037;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02339 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-839467) 67108864, degreeTerms% "02339 1;02340 -\
    1;11999 -1;12491 -1;13038 -1;13226 -1;13093 -1;13273 -1;13880 -1;14156 -1;13104 -1;13287 -1;13\
    887 -1;14163 -1;13932 -1;14208 -1;14367 -1;14459 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02340 P003.1018;11999 P003.1053;12491 P003.1032;13038 P003.1044;13226 P003.1033;13093 P003.106\
    1;13273 P003.1034;13880 P003.1045;14156 P003.1035;13104 P003.1054;13287 P003.1036;13887 P003.1\
    046;14163 P003.1037;13932 P003.1052;14208 P003.1038;14367 P003.1047;14459 P003.1039"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1129) 8388608, degreeTerms% "04658 1;04663 \
    -1;16169 -1;16645 -1;16652 -1;17899 -1;16655 -1;17900 -1;17906 -1;21613 -1;21743 -2;22450 \
    -2;22458 -2;23135 -2;22460 -2;23136 -2;23144 -2;23462 -2;23599 -1;23884 -1;23891 -1;24068 \
    -1;23893 -1;24069 -1;24076 -1;24123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04663 P003.1024;16169 R000.0309;16645 R000.0310;16652 R000.0311;17899 R000.0312;16655 R000.031\
    3;17900 R000.0314;17906 R000.0315;21613 R000.0316;21743 R000.0317;22450 R000.0318;22458 R000.0\
    319;23135 R001.0320;22460 R001.0321;23136 R001.0322;23144 R001.0323;23462 R001.0324;21743 R001\
    .0325;22450 R001.0326;22458 R001.0327;23135 R001.0328;22460 R001.0329;23136 R001.0330;23144 R0\
    01.0331;23462 R001.0332;23599 R001.0333;23884 R001.0334;23891 R001.0335;24068 R001.0336;23893 \
    R001.0337;24069 R001.0338;24076 R001.0339;24123 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (385541) 67108864, degreeTerms% "04658 1;0466\
    2 -1;16488 -1;16645 -1;17827 -1;17899 -1;17828 -1;17900 -1;21596 -1;21613 -1;22402 -2;2245\
    0 -2;23084 -2;23135 -2;23085 -2;23136 -2;23428 -2;23462 -2;23842 -1;23884 -1;24023 -1;2406\
    8 -1;24024 -1;24069 -1;24104 -1;24123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04662 P003.1024;16488 R001.0341;16645 R000.0310;17827 R001.0342;17899 R000.0312;17828 R001.034\
    3;17900 R000.0314;21596 R001.0344;21613 R000.0316;22402 R001.0345;22450 R000.0318;23084 R001.0\
    346;23135 R001.0320;23085 R001.0347;23136 R001.0322;23428 R001.0348;23462 R001.0324;22402 R001\
    .0349;22450 R001.0326;23084 R001.0350;23135 R001.0328;23085 R001.0351;23136 R001.0330;23428 R0\
    01.0352;23462 R001.0332;23842 R001.0353;23884 R001.0334;24023 R001.0354;24068 R001.0336;24024 \
    R001.0355;24069 R001.0338;24104 R001.0356;24123 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-705499) 67108864, degreeTerms% "04658 1;04661 -\
    1;16494 -1;16652 -1;17827 -1;17899 -1;17835 -1;17906 -1;21596 -1;21613 -1;22410 -2;22458 -2;23\
    084 -2;23135 -2;23093 -2;23144 -2;23428 -2;23462 -2;23849 -1;23891 -1;24023 -1;24068 -1;24031 \
    -1;24076 -1;24104 -1;24123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04661 P003.1024;16494 R001.0358;16652 R000.0311;17827 R001.0342;17899 R000.0312;17835 R001.035\
    9;17906 R000.0315;21596 R001.0344;21613 R000.0316;22410 R001.0360;22458 R000.0319;23084 R001.0\
    346;23135 R001.0320;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;22410 R001\
    .0362;22458 R001.0327;23084 R001.0350;23135 R001.0328;23093 R001.0363;23144 R001.0331;23428 R0\
    01.0352;23462 R001.0332;23849 R001.0364;23891 R001.0335;24023 R001.0354;24068 R001.0336;24031 \
    R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (6179) 1048576, degreeTerms% "04658 1;04660 \
    -1;16497 -1;16655 -1;17828 -1;17900 -1;17835 -1;17906 -1;21596 -1;21613 -1;22412 -2;22460 \
    -2;23085 -2;23136 -2;23093 -2;23144 -2;23428 -2;23462 -2;23851 -1;23893 -1;24024 -1;24069 \
    -1;24031 -1;24076 -1;24104 -1;24123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04660 P003.1024;16497 R001.0372;16655 R000.0313;17828 R001.0343;17900 R000.0314;17835 R001.035\
    9;17906 R000.0315;21596 R001.0344;21613 R000.0316;22412 R001.0368;22460 R001.0321;23085 R001.0\
    347;23136 R001.0322;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;22412 R001\
    .0373;22460 R001.0329;23085 R001.0351;23136 R001.0330;23093 R001.0363;23144 R001.0331;23428 R0\
    01.0352;23462 R001.0332;23851 R001.0370;23893 R001.0337;24024 R001.0355;24069 R001.0338;24031 \
    R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04658 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4925) 2097152, degreeTerms% "04658 1;0465\
    9 -1;21676 -1;21743 -1;22402 -1;22450 -1;22410 -1;22458 -1;23084 -1;23135 -1;22412 -1;2246\
    0 -1;23085 -1;23136 -1;23093 -1;23144 -1;23428 -1;23462 -1;23578 -1;23599 -1;23842 -1;2388\
    4 -1;23849 -1;23891 -1;24023 -1;24068 -1;23851 -1;23893 -1;24024 -1;24069 -1;24031 -1;2407\
    6 -1;24104 -1;24123 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04659 R001.0366;21676 R001.0367;21743 R000.0317;22402 R001.0345;22450 R000.0318;22410 R001.036\
    0;22458 R000.0319;23084 R001.0346;23135 R001.0320;22412 R001.0368;22460 R001.0321;23085 R001.0\
    347;23136 R001.0322;23093 R001.0361;23144 R001.0323;23428 R001.0348;23462 R001.0324;23578 R001\
    .0369;23599 R001.0333;23842 R001.0353;23884 R001.0334;23849 R001.0364;23891 R001.0335;24023 R0\
    01.0354;24068 R001.0336;23851 R001.0370;23893 R001.0337;24024 R001.0355;24069 R001.0338;24031 \
    R001.0365;24076 R001.0339;24104 R001.0356;24123 R001.0340"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-4925) 2097152, degreeTerms% "04658 1;0465\
    9 -1;21676 -1;21743 -1;22402 -1;22450 -1;22410 -1;22458 -1;23084 -1;23135 -1;22412 -1;2246\
    0 -1;23085 -1;23136 -1;23093 -1;23144 -1;23428 -1;23462 -1;23578 -1;23599 -1;23842 -1;2388\
    4 -1;23849 -1;23891 -1;24023 -1;24068 -1;23851 -1;23893 -1;24024 -1;24069 -1;24031 -1;2407\
    6 -1;24104 -1;24123 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-24895) 16777216, degreeTerms% "00719 1;00720 -\
    1;02360 -1;03333 -1;03420 -2;03700 -2;03695 -1;03784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00720 P001.0480;02360 P003.1062;03420 P003.1020;03420 P003.1014;03695 P003.1015;03333 P003.102\
    3;03700 P003.1063;03700 P003.1064;03784 P003.1017"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-705791) 16777216, degreeTerms% "00719 1;00722 \
    -1;02355 -1;03333 -1;03414 -2;03700 -2;03691 -1;03784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00722 P001.0480;02355 P003.1065;03414 P003.1019;03414 P003.1013;03691 P000.0272;03333 P003.102\
    3;03700 P003.1063;03700 P003.1064;03784 P003.1017"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (234045) 16777216, degreeTerms% "00719 1;00724 -\
    1;02350 -1;03420 -1;03414 -1;03700 -1;03328 -1;03695 -1;03691 -1;03784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00724 P003.1066;02350 P003.1018;03328 P000.0174;03414 P003.1019;03691 P000.0272;03420 P003.102\
    0;03695 P003.1015;03700 P003.1063;03784 P003.1017"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03728


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00719 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (234045) 16777216, degreeTerms% "00719 1;0072\
    4 -1;02350 -1;03420 -1;03414 -1;03700 -1;03328 -1;03695 -1;03691 -1;03784 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00724 P003.1066;02350 P003.1018;03328 P000.0174;03414 P003.1019;03691 P000.0272;03420 P003.102\
    0;03695 P003.1015;03700 P003.1063;03784 P003.1017"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-46657) 4194304, degreeTerms% "02356 1;02360 -1;\
    04668 -1;06854 -1;06895 -2;09401 -2;09424 -1;12261 -1;12496 -1;13232 -1;13280 -2;14170 -2;1420\
    1 -1;14465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02360 P003.1018;04668 P003.1024;06854 P003.1025;06895 P003.1026;09401 P003.1027;06895 P003.102\
    8;09401 P003.1029;09424 P003.1030;12261 P003.1031;12496 P003.1032;13232 P003.1033;13280 P003.1\
    034;14170 P003.1035;13280 P003.1036;14170 P003.1037;14201 P003.1038;14465 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-244339) 16777216, degreeTerms% "02356 1;02359 -\
    1;05904 -1;06854 -1;08962 -2;09401 -2;12173 -1;12261 -1;13054 -1;13232 -1;13894 -2;14170 -2;14\
    373 -1;14465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02359 P003.1018;05904 P003.1060;06854 P003.1025;08962 P003.1041;09401 P003.1027;08962 P003.104\
    2;09401 P003.1029;12173 P003.1043;12261 P003.1031;13054 P003.1044;13232 P003.1033;13894 P003.1\
    045;14170 P003.1035;13894 P003.1046;14170 P003.1037;14373 P003.1047;14465 P003.1039"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-436211) 33554432, degreeTerms% "02356 1;02358 -\
    1;05933 -1;06895 -1;08962 -1;09401 -1;08987 -1;09424 -1;12173 -1;12261 -1;13097 -1;13280 -1;13\
    894 -1;14170 -1;13925 -1;14201 -1;14373 -1;14465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02358 P003.1048;05933 R001.0375;06895 P003.1026;08962 P003.1041;09401 P003.1027;08987 P003.105\
    0;09424 P003.1030;12173 P003.1043;12261 P003.1031;13097 P003.1067;13280 P003.1034;13894 P003.1\
    045;14170 P003.1035;13925 P003.1052;14201 P003.1038;14373 P003.1047;14465 P003.1039"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-436211) 33554432, degreeTerms% "02356 1;02358 -\
    1;05933 -1;06895 -1;08962 -1;09401 -1;08987 -1;09424 -1;12173 -1;12261 -1;13097 -1;13280 -1;13\
    894 -1;14170 -1;13925 -1;14201 -1;14373 -1;14465 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02356 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-375567) 67108864, degreeTerms% "02356 1;02357 -\
    1;12005 -1;12496 -1;13054 -1;13232 -1;13097 -2;13280 -2;13894 -2;14170 -2;13925 -1;14201 -1;14\
    373 -1;14465 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02357 P003.1018;12005 P003.1053;12496 P003.1032;13054 P003.1044;13232 P003.1033;13097 P003.106\
    7;13280 P003.1034;13894 P003.1045;14170 P003.1035;13097 P003.1068;13280 P003.1036;13894 P003.1\
    046;14170 P003.1037;13925 P003.1052;14201 P003.1038;14373 P003.1047;14465 P003.1039"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-121751) 67108864, degreeTerms% "04664 1;04668 -\
    1;16170 -1;16647 -1;16653 -2;17901 -2;17905 -1;21614 -1;21744 -2;22451 -2;22459 -4;23137 -4;23\
    143 -2;23463 -2;23600 -1;23885 -1;23892 -2;24070 -2;24075 -1;24124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04668 P003.1024;16170 R000.0309;16647 R000.0310;16653 R000.0311;17901 R000.0312;16653 R000.031\
    3;17901 R000.0314;17905 R000.0315;21614 R000.0316;21744 R000.0317;22451 R000.0318;22459 R000.0\
    319;23137 R001.0320;22459 R001.0321;23137 R001.0322;23143 R001.0323;23463 R001.0324;21744 R001\
    .0325;22451 R001.0326;22459 R001.0327;23137 R001.0328;22459 R001.0329;23137 R001.0330;23143 R0\
    01.0331;23463 R001.0332;23600 R001.0333;23885 R001.0334;23892 R001.0335;24070 R001.0336;23892 \
    R001.0337;24070 R001.0338;24075 R001.0339;24124 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (35917) 33554432, degreeTerms% "04664 1;04667 -1;\
    16490 -1;16647 -1;17830 -2;17901 -2;21598 -1;21614 -1;22403 -2;22451 -2;23086 -4;23137 -4;2342\
    9 -2;23463 -2;23843 -1;23885 -1;24025 -2;24070 -2;24105 -1;24124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04667 P003.1024;16490 R001.0341;16647 R000.0310;17830 R001.0342;17901 R000.0312;17830 R001.034\
    3;17901 R000.0314;21598 R001.0344;21614 R000.0316;22403 R001.0345;22451 R000.0318;23086 R001.0\
    346;23137 R001.0320;23086 R001.0347;23137 R001.0322;23429 R001.0348;23463 R001.0324;22403 R001\
    .0349;22451 R001.0326;23086 R001.0350;23137 R001.0328;23086 R001.0351;23137 R001.0330;23429 R0\
    01.0352;23463 R001.0332;23843 R001.0353;23885 R001.0334;24025 R001.0354;24070 R001.0336;24025 \
    R001.0355;24070 R001.0338;24105 R001.0356;24124 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-7143) 8388608, degreeTerms% "04664 1;04666 \
    -1;16495 -1;16653 -1;17830 -1;17901 -1;17834 -1;17905 -1;21598 -1;21614 -1;22411 -2;22459 \
    -2;23086 -2;23137 -2;23092 -2;23143 -2;23429 -2;23463 -2;23850 -1;23892 -1;24025 -1;24070 \
    -1;24030 -1;24075 -1;24105 -1;24124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04666 R001.0357;16495 R001.0358;16653 R000.0311;17830 R001.0342;17901 R000.0312;17834 R001.035\
    9;17905 R000.0315;21598 R001.0344;21614 R000.0316;22411 R001.0360;22459 R000.0319;23086 R001.0\
    346;23137 R001.0320;23092 R001.0361;23143 R001.0323;23429 R001.0348;23463 R001.0324;22411 R001\
    .0362;22459 R001.0327;23086 R001.0350;23137 R001.0328;23092 R001.0363;23143 R001.0331;23429 R0\
    01.0352;23463 R001.0332;23850 R001.0364;23892 R001.0335;24025 R001.0354;24070 R001.0336;24030 \
    R001.0365;24075 R001.0339;24105 R001.0356;24124 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-7143) 8388608, degreeTerms% "04664 1;04666 \
    -1;16495 -1;16653 -1;17830 -1;17901 -1;17834 -1;17905 -1;21598 -1;21614 -1;22411 -2;22459 \
    -2;23086 -2;23137 -2;23092 -2;23143 -2;23429 -2;23463 -2;23850 -1;23892 -1;24025 -1;24070 \
    -1;24030 -1;24075 -1;24105 -1;24124 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04664 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-111543) 16777216, degreeTerms% "04664 1;04665 \
    -1;21677 -1;21744 -1;22403 -1;22451 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -1;23143 -1;2\
    3429 -1;23463 -1;23579 -1;23600 -1;23843 -1;23885 -1;23850 -2;23892 -2;24025 -2;24070 -2;2403\
    0 -1;24075 -1;24105 -1;24124 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04665 R001.0366;21677 R001.0367;21744 R000.0317;22403 R001.0345;22451 R000.0318;22411 R001.036\
    0;22459 R000.0319;23086 R001.0346;23137 R001.0320;22411 R001.0368;22459 R001.0321;23086 R001.0\
    347;23137 R001.0322;23092 R001.0361;23143 R001.0323;23429 R001.0348;23463 R001.0324;23579 R001\
    .0369;23600 R001.0333;23843 R001.0353;23885 R001.0334;23850 R001.0364;23892 R001.0335;24025 R0\
    01.0354;24070 R001.0336;23850 R001.0370;23892 R001.0337;24025 R001.0355;24070 R001.0338;24030 \
    R001.0365;24075 R001.0339;24105 R001.0356;24124 R001.0340"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-111543) 16777216, degreeTerms% "04664 1;04665 \
    -1;21677 -1;21744 -1;22403 -1;22451 -1;22411 -2;22459 -2;23086 -2;23137 -2;23092 -1;23143 -1;2\
    3429 -1;23463 -1;23579 -1;23600 -1;23843 -1;23885 -1;23850 -2;23892 -2;24025 -2;24070 -2;2403\
    0 -1;24075 -1;24105 -1;24124 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-2705313) 67108864, degreeTerms% "02368 1;0237\
    1 -1;04673 -1;06946 -3;09443 -3;12265 -1;12449 -1;13293 -3;14214 -3;14470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02371 P003.1018;04673 P003.1024;06946 P003.1025;06946 P003.1026;09443 P003.1027;06946 P003.102\
    8;09443 P003.1029;09443 P003.1030;12265 P003.1031;12449 P003.1032;13293 P003.1033;13293 P003.1\
    034;14214 P003.1035;13293 P003.1036;14214 P003.1037;14214 P003.1038;14470 P003.1039"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 \
    -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;1\
    4378 -1;14470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02370 P003.1069;05953 P003.1040;06946 P003.1025;09007 P003.1041;09443 P003.1027;09007 P003.104\
    2;09443 P003.1029;12185 P003.1043;12265 P003.1031;13110 P003.1058;13293 P003.1033;13938 P003.1\
    045;14214 P003.1035;13938 P003.1046;14214 P003.1037;14378 P003.1047;14470 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 \
    -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;1\
    4378 -1;14470 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-400439) 33554432, degreeTerms% "02368 1;02370 \
    -1;05953 -1;06946 -1;09007 -2;09443 -2;12185 -1;12265 -1;13110 -1;13293 -1;13938 -2;14214 -2;1\
    4378 -1;14470 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows03728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03744


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02368 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1015245) 67108864, degreeTerms% "02368 1;02369 \
    -1;11946 -1;12449 -1;13110 -3;13293 -3;13938 -3;14214 -3;14378 -1;14470 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02369 P003.1018;11946 P003.1053;12449 P003.1032;13110 P003.1058;13293 P003.1033;13110 P003.105\
    1;13293 P003.1034;13938 P003.1045;14214 P003.1035;13110 P003.1054;13293 P003.1036;13938 P003.1\
    046;14214 P003.1037;13938 P003.1052;14214 P003.1038;14378 P003.1047;14470 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4579387) 67108864, degreeTerms% "04669 1;04673 \
    -1;16171 -1;16661 -3;17908 -3;21615 -1;21733 -1;22461 -3;23145 -3;23464 -1;21745 -1;22467 -3;2\
    3151 -3;23469 -1;23601 -1;23894 -3;24077 -3;24125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04673 P003.1024;16171 R000.0309;16661 R000.0310;16661 R000.0311;17908 R000.0312;16661 R000.031\
    3;17908 R000.0314;17908 R000.0315;21615 R000.0316;21733 R000.0317;22461 R000.0318;22461 R000.0\
    319;23145 R001.0320;22461 R001.0321;23145 R001.0322;23145 R001.0323;23464 R001.0324;21745 R001\
    .0325;22467 R001.0326;22467 R001.0327;23151 R001.0328;22467 R001.0329;23151 R001.0330;23151 R0\
    01.0331;23469 R001.0332;23601 R001.0333;23894 R001.0334;23894 R001.0335;24077 R001.0336;23894 \
    R001.0337;24077 R001.0338;24077 R001.0339;24125 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;0467\
    2 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;2314\
    5 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;2389\
    4 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04672 R001.0376;16498 R001.0341;16661 R000.0310;17837 R001.0342;17908 R000.0312;17837 R001.034\
    3;17908 R000.0314;21600 R001.0344;21615 R000.0316;22413 R001.0345;22461 R000.0318;23094 R001.0\
    346;23145 R001.0320;23094 R001.0347;23145 R001.0322;23430 R001.0348;23464 R001.0324;22419 R001\
    .0349;22467 R001.0326;23100 R001.0350;23151 R001.0328;23100 R001.0351;23151 R001.0330;23435 R0\
    01.0352;23469 R001.0332;23852 R001.0353;23894 R001.0334;24032 R001.0354;24077 R001.0336;24032 \
    R001.0355;24077 R001.0338;24106 R001.0356;24125 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;0467\
    2 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;2314\
    5 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;2389\
    4 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (203019) 33554432, degreeTerms% "04669 1;0467\
    2 -1;16498 -1;16661 -1;17837 -2;17908 -2;21600 -1;21615 -1;22413 -1;22461 -1;23094 -2;2314\
    5 -2;23430 -1;23464 -1;22419 -1;22467 -1;23100 -2;23151 -2;23435 -1;23469 -1;23852 -1;2389\
    4 -1;24032 -2;24077 -2;24106 -1;24125 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-706177) 67108864, degreeTerms% "04669 1;04671 -\
    1;21667 -1;21733 -1;22413 -3;22461 -3;23094 -3;23145 -3;23430 -1;23464 -1;23580 -1;23601 -1;23\
    852 -3;23894 -3;24032 -3;24077 -3;24106 -1;24125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04671 P003.1024;21667 R001.0367;21733 R000.0317;22413 R001.0345;22461 R000.0318;22413 R001.036\
    0;22461 R000.0319;23094 R001.0346;23145 R001.0320;22413 R001.0368;22461 R001.0321;23094 R001.0\
    347;23145 R001.0322;23094 R001.0361;23145 R001.0323;23430 R001.0348;23464 R001.0324;23580 R001\
    .0369;23601 R001.0333;23852 R001.0353;23894 R001.0334;23852 R001.0364;23894 R001.0335;24032 R0\
    01.0354;24077 R001.0336;23852 R001.0370;23894 R001.0337;24032 R001.0355;24077 R001.0338;24032 \
    R001.0365;24077 R001.0339;24106 R001.0356;24125 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04669 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-954477) 16777216, degreeTerms% "04669 1;04670 -\
    1;21678 -1;21745 -1;22419 -3;22467 -3;23100 -3;23151 -3;23435 -1;23469 -1;23580 -1;23601 -1;23\
    852 -3;23894 -3;24032 -3;24077 -3;24106 -1;24125 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04670 P003.1024;21678 R001.0374;21745 R001.0325;22419 R001.0349;22467 R001.0326;22419 R001.036\
    2;22467 R001.0327;23100 R001.0350;23151 R001.0328;22419 R001.0373;22467 R001.0329;23100 R001.0\
    351;23151 R001.0330;23100 R001.0363;23151 R001.0331;23435 R001.0352;23469 R001.0332;23580 R001\
    .0369;23601 R001.0333;23852 R001.0353;23894 R001.0334;23852 R001.0364;23894 R001.0335;24032 R0\
    01.0354;24077 R001.0336;23852 R001.0370;23894 R001.0337;24032 R001.0355;24077 R001.0338;24032 \
    R001.0365;24077 R001.0339;24106 R001.0356;24125 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-907137) 67108864, degreeTerms% "04674 1;04677 -\
    1;16172 -1;16662 -3;17909 -3;21616 -1;21736 -2;22462 -6;23146 -6;23465 -2;23602 -1;23895 -3;24\
    078 -3;24126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04677 P003.1024;16172 R000.0309;16662 R000.0310;16662 R000.0311;17909 R000.0312;16662 R000.031\
    3;17909 R000.0314;17909 R000.0315;21616 R000.0316;21736 R000.0317;22462 R000.0318;22462 R000.0\
    319;23146 R001.0320;22462 R001.0321;23146 R001.0322;23146 R001.0323;23465 R001.0324;21736 R001\
    .0325;22462 R001.0326;22462 R001.0327;23146 R001.0328;22462 R001.0329;23146 R001.0330;23146 R0\
    01.0331;23465 R001.0332;23602 R001.0333;23895 R001.0334;23895 R001.0335;24078 R001.0336;23895 \
    R001.0337;24078 R001.0338;24078 R001.0339;24126 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;04676 -1;\
    16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;23146 -4;2343\
    1 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04676 R001.0376;16499 R001.0341;16662 R000.0310;17838 R001.0342;17909 R000.0312;17838 R001.034\
    3;17909 R000.0314;21601 R001.0344;21616 R000.0316;22414 R001.0345;22462 R000.0318;23095 R001.0\
    346;23146 R001.0320;23095 R001.0347;23146 R001.0322;23431 R001.0348;23465 R001.0324;22414 R001\
    .0349;22462 R001.0326;23095 R001.0350;23146 R001.0328;23095 R001.0351;23146 R001.0330;23431 R0\
    01.0352;23465 R001.0332;23853 R001.0353;23895 R001.0334;24033 R001.0354;24078 R001.0336;24033 \
    R001.0355;24078 R001.0338;24107 R001.0356;24126 R001.0340"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;04676 -1;\
    16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;23146 -4;2343\
    1 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (42079) 67108864, degreeTerms% "04674 1;0467\
    6 -1;16499 -1;16662 -1;17838 -2;17909 -2;21601 -1;21616 -1;22414 -2;22462 -2;23095 -4;2314\
    6 -4;23431 -2;23465 -2;23853 -1;23895 -1;24033 -2;24078 -2;24107 -1;24126 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04674 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-831219) 67108864, degreeTerms% "04674 1;04675 \
    -1;21669 -1;21736 -1;22414 -3;22462 -3;23095 -3;23146 -3;23431 -1;23465 -1;23581 -1;23602 -1;2\
    3853 -3;23895 -3;24033 -3;24078 -3;24107 -1;24126 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04675 R001.0366;21669 R001.0367;21736 R000.0317;22414 R001.0345;22462 R000.0318;22414 R001.036\
    0;22462 R000.0319;23095 R001.0346;23146 R001.0320;22414 R001.0368;22462 R001.0321;23095 R001.0\
    347;23146 R001.0322;23095 R001.0361;23146 R001.0323;23431 R001.0348;23465 R001.0324;23581 R001\
    .0369;23602 R001.0333;23853 R001.0353;23895 R001.0334;23853 R001.0364;23895 R001.0335;24033 R0\
    01.0354;24078 R001.0336;23853 R001.0370;23895 R001.0337;24033 R001.0355;24078 R001.0338;24033 \
    R001.0365;24078 R001.0339;24107 R001.0356;24126 R001.0340"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-831219) 67108864, degreeTerms% "04674 1;04675 \
    -1;21669 -1;21736 -1;22414 -3;22462 -3;23095 -3;23146 -3;23431 -1;23465 -1;23581 -1;23602 -1;2\
    3853 -3;23895 -3;24033 -3;24078 -3;24107 -1;24126 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-618281) 33554432, degreeTerms% "02383 1;02387 \
    -1;04683 -1;06953 -2;09448 -1;06965 -1;09455 -2;12270 -1;12470 -1;13312 -2;14233 -1;13318 -1;1\
    4240 -2;14480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02387 P003.1018;04683 P003.1024;06953 P003.1025;06953 P003.1026;09448 P003.1027;06965 P003.102\
    8;09455 P003.1029;09455 P003.1030;12270 P003.1031;12470 P003.1032;13312 P003.1033;13312 P003.1\
    034;14233 P003.1035;13318 P003.1036;14240 P003.1037;14240 P003.1038;14480 P003.1039"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1082959) 67108864, degreeTerms% "02383 1;0\
    2386 -1;05939 -1;06953 -1;09013 -1;09448 -1;09020 -1;09455 -1;12191 -1;12270 -1;13079 -1;1\
    3312 -1;13957 -1;14233 -1;13964 -1;14240 -1;14388 -1;14480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02386 P003.1057;05939 P003.1060;06953 P003.1025;09013 P003.1041;09448 P003.1027;09020 P003.104\
    2;09455 P003.1029;12191 P003.1043;12270 P003.1031;13079 P003.1044;13312 P003.1033;13957 P003.1\
    045;14233 P003.1035;13964 P003.1046;14240 P003.1037;14388 P003.1047;14480 P003.1039"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1082959) 67108864, degreeTerms% "02383 1;0\
    2386 -1;05939 -1;06953 -1;09013 -1;09448 -1;09020 -1;09455 -1;12191 -1;12270 -1;13079 -1;1\
    3312 -1;13957 -1;14233 -1;13964 -1;14240 -1;14388 -1;14480 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03760


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1639641) 67108864, degreeTerms% "02383 1;02385 \
    -1;05963 -1;06965 -1;09020 -2;09455 -2;12191 -1;12270 -1;13126 -1;13318 -1;13964 -2;14240 -2;1\
    4388 -1;14480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02385 P003.1018;05963 P003.1059;06965 P003.1028;09020 P003.1042;09455 P003.1029;09020 P003.105\
    0;09455 P003.1030;12191 P003.1043;12270 P003.1031;13126 P003.1054;13318 P003.1036;13964 P003.1\
    046;14240 P003.1037;13964 P003.1052;14240 P003.1038;14388 P003.1047;14480 P003.1039"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02383 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1014745) 16777216, degreeTerms% "02383 1;02384 \
    -1;11963 -1;12470 -1;13079 -2;13312 -2;13957 -1;14233 -1;13126 -1;13318 -1;13964 -2;14240 -2;1\
    4388 -1;14480 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02384 P003.1018;11963 P003.1053;12470 P003.1032;13079 P003.1044;13312 P003.1033;13079 P003.106\
    1;13312 P003.1034;13957 P003.1045;14233 P003.1035;13126 P003.1054;13318 P003.1036;13964 P003.1\
    046;14240 P003.1037;13964 P003.1052;14240 P003.1038;14388 P003.1047;14480 P003.1039"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (477125) 67108864, degreeTerms% "04678 1;0468\
    3 -1;16173 -1;16663 -2;17910 -1;16665 -1;17911 -2;21617 -1;21738 -1;22465 -2;23149 -1;2246\
    6 -1;23150 -2;23468 -1;21747 -1;22470 -2;23154 -1;22471 -1;23155 -2;23472 -1;23605 -1;2389\
    9 -2;24082 -1;23900 -1;24083 -2;24129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04683 P003.1024;16173 R000.0309;16663 R000.0310;16663 R000.0311;17910 R000.0312;16665 R000.031\
    3;17911 R000.0314;17911 R000.0315;21617 R000.0316;21738 R000.0317;22465 R000.0318;22465 R000.0\
    319;23149 R001.0320;22466 R001.0321;23150 R001.0322;23150 R001.0323;23468 R001.0324;21747 R001\
    .0325;22470 R001.0326;22470 R001.0327;23154 R001.0328;22471 R001.0329;23155 R001.0330;23155 R0\
    01.0331;23472 R001.0332;23605 R001.0333;23899 R001.0334;23899 R001.0335;24082 R001.0336;23900 \
    R001.0337;24083 R001.0338;24083 R001.0339;24129 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-24019) 33554432, degreeTerms% "04678 1;0468\
    2 -1;16500 -1;16663 -1;17839 -1;17910 -1;17840 -1;17911 -1;21602 -1;21617 -1;22417 -1;2246\
    5 -1;23098 -1;23149 -1;23099 -1;23150 -1;23434 -1;23468 -1;22422 -1;22470 -1;23103 -1;2315\
    4 -1;23104 -1;23155 -1;23438 -1;23472 -1;23857 -1;23899 -1;24037 -1;24082 -1;24038 -1;2408\
    3 -1;24110 -1;24129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04682 R001.0371;16500 R001.0341;16663 R000.0310;17839 R001.0342;17910 R000.0312;17840 R001.034\
    3;17911 R000.0314;21602 R001.0344;21617 R000.0316;22417 R001.0345;22465 R000.0318;23098 R001.0\
    346;23149 R001.0320;23099 R001.0347;23150 R001.0322;23434 R001.0348;23468 R001.0324;22422 R001\
    .0349;22470 R001.0326;23103 R001.0350;23154 R001.0328;23104 R001.0351;23155 R001.0330;23438 R0\
    01.0352;23472 R001.0332;23857 R001.0353;23899 R001.0334;24037 R001.0354;24082 R001.0336;24038 \
    R001.0355;24083 R001.0338;24110 R001.0356;24129 R001.0340"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-24019) 33554432, degreeTerms% "04678 1;0468\
    2 -1;16500 -1;16663 -1;17839 -1;17910 -1;17840 -1;17911 -1;21602 -1;21617 -1;22417 -1;2246\
    5 -1;23098 -1;23149 -1;23099 -1;23150 -1;23434 -1;23468 -1;22422 -1;22470 -1;23103 -1;2315\
    4 -1;23104 -1;23155 -1;23438 -1;23472 -1;23857 -1;23899 -1;24037 -1;24082 -1;24038 -1;2408\
    3 -1;24110 -1;24129 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-81383) 16777216, degreeTerms% "04678 1;0468\
    1 -1;16502 -1;16665 -1;17840 -2;17911 -2;21602 -1;21617 -1;22418 -1;22466 -1;23099 -2;2315\
    0 -2;23434 -1;23468 -1;22423 -1;22471 -1;23104 -2;23155 -2;23438 -1;23472 -1;23858 -1;2390\
    0 -1;24038 -2;24083 -2;24110 -1;24129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04681 P003.1024;16502 R001.0372;16665 R000.0313;17840 R001.0343;17911 R000.0314;17840 R001.035\
    9;17911 R000.0315;21602 R001.0344;21617 R000.0316;22418 R001.0368;22466 R001.0321;23099 R001.0\
    347;23150 R001.0322;23099 R001.0361;23150 R001.0323;23434 R001.0348;23468 R001.0324;22423 R001\
    .0373;22471 R001.0329;23104 R001.0351;23155 R001.0330;23104 R001.0363;23155 R001.0331;23438 R0\
    01.0352;23472 R001.0332;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 \
    R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-509203) 33554432, degreeTerms% "04678 1;04680 -\
    1;21671 -1;21738 -1;22417 -2;22465 -2;23098 -1;23149 -1;22418 -1;22466 -1;23099 -2;23150 -2;23\
    434 -1;23468 -1;23584 -1;23605 -1;23857 -2;23899 -2;24037 -1;24082 -1;23858 -1;23900 -1;24038 \
    -2;24083 -2;24110 -1;24129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04680 P003.1024;21671 R001.0367;21738 R000.0317;22417 R001.0345;22465 R000.0318;22417 R001.036\
    0;22465 R000.0319;23098 R001.0346;23149 R001.0320;22418 R001.0368;22466 R001.0321;23099 R001.0\
    347;23150 R001.0322;23099 R001.0361;23150 R001.0323;23434 R001.0348;23468 R001.0324;23584 R001\
    .0369;23605 R001.0333;23857 R001.0353;23899 R001.0334;23857 R001.0364;23899 R001.0335;24037 R0\
    01.0354;24082 R001.0336;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 \
    R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04678 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (248487) 67108864, degreeTerms% "04678 1;0467\
    9 -1;21680 -1;21747 -1;22422 -2;22470 -2;23103 -1;23154 -1;22423 -1;22471 -1;23104 -2;2315\
    5 -2;23438 -1;23472 -1;23584 -1;23605 -1;23857 -2;23899 -2;24037 -1;24082 -1;23858 -1;2390\
    0 -1;24038 -2;24083 -2;24110 -1;24129 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04679 P003.1024;21680 R001.0374;21747 R001.0325;22422 R001.0349;22470 R001.0326;22422 R001.036\
    2;22470 R001.0327;23103 R001.0350;23154 R001.0328;22423 R001.0373;22471 R001.0329;23104 R001.0\
    351;23155 R001.0330;23104 R001.0363;23155 R001.0331;23438 R001.0352;23472 R001.0332;23584 R001\
    .0369;23605 R001.0333;23857 R001.0353;23899 R001.0334;23857 R001.0364;23899 R001.0335;24037 R0\
    01.0354;24082 R001.0336;23858 R001.0370;23900 R001.0337;24038 R001.0355;24083 R001.0338;24038 \
    R001.0365;24083 R001.0339;24110 R001.0356;24129 R001.0340"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-558541) 16777216, degreeTerms% "00679 1;00680 -\
    1;02403 -1;03349 -2;03647 -1;03518 -1;03711 -2;03761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00680 P001.0480;02403 P003.1056;03349 P003.1020;03349 P003.1014;03647 P003.1015;03518 P003.102\
    3;03711 P003.1021;03711 P003.1016;03761 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-248601) 16777216, degreeTerms% "00679 1;00685 -\
    1;02281 -1;03349 -1;03279 -1;03647 -1;03340 -1;03711 -1;03643 -1;03761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00685 P003.1066;02281 P003.1018;03279 P000.0174;03340 P003.1019;03643 P000.0281;03349 P003.102\
    0;03647 P003.1015;03711 P003.1021;03761 P003.1070"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-248601) 16777216, degreeTerms% "00679 1;00685 \
    -1;02281 -1;03349 -1;03279 -1;03647 -1;03340 -1;03711 -1;03643 -1;03761 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00679 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-8205225) 67108864, degreeTerms% "00679 1;0068\
    2 -1;02393 -1;03518 -1;03340 -2;03711 -2;03643 -1;03761 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00682 P001.0480;02393 P003.1022;03340 P003.1019;03340 P003.1013;03643 P000.0281;03518 P003.102\
    3;03711 P003.1021;03711 P003.1016;03761 P003.1070"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-374605) 67108864, degreeTerms% "02399 1;02403 \
    -1;04688 -1;06972 -2;09460 -1;07010 -1;09474 -2;12275 -1;12510 -1;13369 -2;14306 -1;13388 -1;1\
    4320 -2;14485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02403 P003.1018;04688 P003.1024;06972 P003.1025;06972 P003.1026;09460 P003.1027;07010 P003.102\
    8;09474 P003.1029;09474 P003.1030;12275 P003.1031;12510 P003.1032;13369 P003.1033;13369 P003.1\
    034;14306 P003.1035;13388 P003.1036;14320 P003.1037;14320 P003.1038;14485 R001.0377"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-273685) 33554432, degreeTerms% "02399 1;02402 \
    -1;05910 -1;06972 -1;09033 -1;09460 -1;09054 -1;09474 -1;12203 -1;12275 -1;13059 -1;13369 -1;1\
    4030 -1;14306 -1;14044 -1;14320 -1;14393 -1;14485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02402 P003.1057;05910 P003.1060;06972 P003.1025;09033 P003.1041;09460 P003.1027;09054 P003.104\
    2;09474 P003.1029;12203 P003.1043;12275 P003.1031;13059 P003.1044;13369 P003.1033;14030 P003.1\
    045;14306 P003.1035;14044 P003.1046;14320 P003.1037;14393 R001.0378;14485 R001.0377"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-273685) 33554432, degreeTerms% "02399 1;02402 \
    -1;05910 -1;06972 -1;09033 -1;09460 -1;09054 -1;09474 -1;12203 -1;12275 -1;13059 -1;13369 -1;1\
    4030 -1;14306 -1;14044 -1;14320 -1;14393 -1;14485 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-322555) 67108864, degreeTerms% "02399 1;02401 \
    -1;05967 -1;07010 -1;09054 -2;09474 -2;12203 -1;12275 -1;13138 -1;13388 -1;14044 -2;14320 -2;1\
    4393 -1;14485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02401 P003.1018;05967 R001.0379;07010 P003.1028;09054 P003.1042;09474 P003.1029;09054 P003.105\
    0;09474 P003.1030;12203 P003.1043;12275 P003.1031;13138 P003.1071;13388 P003.1036;14044 P003.1\
    046;14320 P003.1037;14044 P003.1052;14320 P003.1038;14393 R001.0378;14485 R001.0377"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03760
end
end

/- ENReplay.Batches.Degree.B0059 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03776


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02399 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-932779) 67108864, degreeTerms% "02399 1;02400 -\
    1;12011 -1;12510 -1;13059 -2;13369 -2;14030 -1;14306 -1;13138 -1;13388 -1;14044 -2;14320 -2;14\
    393 -1;14485 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02400 P003.1018;12011 P003.1053;12510 P003.1032;13059 P003.1044;13369 P003.1033;13059 P003.106\
    1;13369 P003.1034;14030 P003.1045;14306 P003.1035;13138 P003.1071;13388 P003.1036;14044 P003.1\
    046;14320 P003.1037;14044 P003.1052;14320 P003.1038;14393 R001.0378;14485 R001.0377"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-684529) 67108864, degreeTerms% "04684 1;04688 -\
    1;16174 -1;16666 -2;17912 -1;16672 -1;17914 -2;21618 -1;21750 -2;22479 -4;23165 -2;22482 -2;23\
    167 -4;23480 -2;23609 -1;23909 -2;24094 -1;23912 -1;24096 -2;24130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04688 P003.1024;16174 R000.0309;16666 R000.0310;16666 R000.0311;17912 R000.0312;16672 R000.031\
    3;17914 R000.0314;17914 R000.0315;21618 R000.0316;21750 R000.0317;22479 R000.0318;22479 R000.0\
    319;23165 R001.0320;22482 R001.0321;23167 R001.0322;23167 R001.0323;23480 R001.0324;21750 R001\
    .0325;22479 R001.0326;22479 R001.0327;23165 R001.0328;22482 R001.0329;23167 R001.0330;23167 R0\
    01.0331;23480 R001.0332;23609 R001.0333;23909 R001.0334;23909 R001.0335;24094 R001.0336;23912 \
    R001.0337;24096 R001.0338;24096 R001.0339;24130 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-472547) 67108864, degreeTerms% "04684 1;04687 -\
    1;16503 -1;16666 -1;17842 -1;17912 -1;17845 -1;17914 -1;21604 -1;21618 -1;22431 -2;22479 -2;23\
    114 -2;23165 -2;23116 -2;23167 -2;23446 -2;23480 -2;23867 -1;23909 -1;24049 -1;24094 -1;24051 \
    -1;24096 -1;24111 -1;24130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04687 R001.0371;16503 R001.0341;16666 R000.0310;17842 R001.0342;17912 R000.0312;17845 R001.034\
    3;17914 R000.0314;21604 R001.0344;21618 R000.0316;22431 R001.0345;22479 R000.0318;23114 R001.0\
    346;23165 R001.0320;23116 R001.0347;23167 R001.0322;23446 R001.0348;23480 R001.0324;22431 R001\
    .0349;22479 R001.0326;23114 R001.0350;23165 R001.0328;23116 R001.0351;23167 R001.0330;23446 R0\
    01.0352;23480 R001.0332;23867 R001.0353;23909 R001.0334;24049 R001.0354;24094 R001.0336;24051 \
    R001.0355;24096 R001.0338;24111 R001.0356;24130 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-472547) 67108864, degreeTerms% "04684 1;04687 -\
    1;16503 -1;16666 -1;17842 -1;17912 -1;17845 -1;17914 -1;21604 -1;21618 -1;22431 -2;22479 -2;23\
    114 -2;23165 -2;23116 -2;23167 -2;23446 -2;23480 -2;23867 -1;23909 -1;24049 -1;24094 -1;24051 \
    -1;24096 -1;24111 -1;24130 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-731855) 67108864, degreeTerms% "04684 1;04686 -\
    1;16509 -1;16672 -1;17845 -2;17914 -2;21604 -1;21618 -1;22434 -2;22482 -2;23116 -4;23167 -4;23\
    446 -2;23480 -2;23870 -1;23912 -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04686 P003.1024;16509 R001.0372;16672 R000.0313;17845 R001.0343;17914 R000.0314;17845 R001.035\
    9;17914 R000.0315;21604 R001.0344;21618 R000.0316;22434 R001.0368;22482 R001.0321;23116 R001.0\
    347;23167 R001.0322;23116 R001.0361;23167 R001.0323;23446 R001.0348;23480 R001.0324;22434 R001\
    .0373;22482 R001.0329;23116 R001.0351;23167 R001.0330;23116 R001.0363;23167 R001.0331;23446 R0\
    01.0352;23480 R001.0332;23870 R001.0370;23912 R001.0337;24051 R001.0355;24096 R001.0338;24051 \
    R001.0365;24096 R001.0339;24111 R001.0356;24130 R001.0340"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04684 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (32383) 8388608, degreeTerms% "04684 1;04685 \
    -1;21683 -1;21750 -1;22431 -2;22479 -2;23114 -1;23165 -1;22434 -1;22482 -1;23116 -2;23167 \
    -2;23446 -1;23480 -1;23588 -1;23609 -1;23867 -2;23909 -2;24049 -1;24094 -1;23870 -1;23912 \
    -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04685 R001.0366;21683 R001.0367;21750 R000.0317;22431 R001.0345;22479 R000.0318;22431 R001.036\
    0;22479 R000.0319;23114 R001.0346;23165 R001.0320;22434 R001.0368;22482 R001.0321;23116 R001.0\
    347;23167 R001.0322;23116 R001.0361;23167 R001.0323;23446 R001.0348;23480 R001.0324;23588 R001\
    .0369;23609 R001.0333;23867 R001.0353;23909 R001.0334;23867 R001.0364;23909 R001.0335;24049 R0\
    01.0354;24094 R001.0336;23870 R001.0370;23912 R001.0337;24051 R001.0355;24096 R001.0338;24051 \
    R001.0365;24096 R001.0339;24111 R001.0356;24130 R001.0340"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (32383) 8388608, degreeTerms% "04684 1;04685 \
    -1;21683 -1;21750 -1;22431 -2;22479 -2;23114 -1;23165 -1;22434 -1;22482 -1;23116 -2;23167 \
    -2;23446 -1;23480 -1;23588 -1;23609 -1;23867 -2;23909 -2;24049 -1;24094 -1;23870 -1;23912 \
    -1;24051 -2;24096 -2;24111 -1;24130 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1026403) 16777216, degreeTerms% "00695 1;00696 \
    -1;02419 -1;03366 -1;03457 -2;03674 -2;03739 -1;03769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00696 P001.0480;02419 P003.1056;03366 P003.1020;03457 P003.1014;03674 P003.1015;03457 P003.102\
    3;03674 P003.1021;03739 P003.1016;03769 P003.1070"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-69321) 8388608, degreeTerms% "00695 1;00708 -1;\
    02297 -1;03366 -1;03291 -2;03674 -2;03655 -1;03769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00708 P001.0480;02297 P003.1018;03291 P000.0174;03291 P003.1019;03655 P000.0281;03366 P003.102\
    0;03674 P003.1015;03674 P003.1021;03769 P003.1070"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00695 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-831011) 67108864, degreeTerms% "00695 1;00699 -\
    1;02329 -1;03457 -1;03291 -1;03674 -1;03398 -1;03739 -1;03655 -1;03769 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00699 P003.1055;02329 P003.1012;03291 P000.0174;03398 P003.1013;03655 P000.0281;03457 P003.101\
    4;03674 P003.1015;03739 P003.1016;03769 P003.1070"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-831011) 67108864, degreeTerms% "00695 1;00699 \
    -1;02329 -1;03457 -1;03291 -1;03674 -1;03398 -1;03739 -1;03655 -1;03769 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-486541) 16777216, degreeTerms% "02415 1;02419 \
    -1;04693 -1;06978 -1;06992 -2;09467 -2;09486 -1;12281 -1;12515 -1;13375 -1;13382 -2;14313 -2;1\
    4326 -1;14490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02419 P003.1018;04693 P003.1024;06978 P003.1025;06992 P003.1026;09467 P003.1027;06992 P003.102\
    8;09467 P003.1029;09486 P003.1030;12281 P003.1031;12515 P003.1032;13375 P003.1033;13382 P003.1\
    034;14313 P003.1035;13382 P003.1036;14313 P003.1037;14326 P003.1038;14490 R001.0377"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-38753) 33554432, degreeTerms% "02415 1;02418 -\
    1;05916 -1;06978 -1;09040 -2;09467 -2;12209 -1;12281 -1;13065 -1;13375 -1;14037 -2;14313 -2;14\
    398 -1;14490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02418 P003.1018;05916 P003.1060;06978 P003.1025;09040 P003.1041;09467 P003.1027;09040 P003.104\
    2;09467 P003.1029;12209 P003.1043;12281 P003.1031;13065 P003.1044;13375 P003.1033;14037 P003.1\
    045;14313 P003.1035;14037 P003.1046;14313 P003.1037;14398 R001.0378;14490 R001.0377"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-296719) 33554432, degreeTerms% "02415 1;02417 \
    -1;05946 -1;06992 -1;09040 -1;09467 -1;09067 -1;09486 -1;12209 -1;12281 -1;13102 -1;13382 -1;1\
    4037 -1;14313 -1;14050 -1;14326 -1;14398 -1;14490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02417 P003.1048;05946 P003.1072;06992 P003.1026;09040 P003.1041;09467 P003.1027;09067 P003.105\
    0;09486 P003.1030;12209 P003.1043;12281 P003.1031;13102 P003.1061;13382 P003.1034;14037 P003.1\
    045;14313 P003.1035;14050 P003.1052;14326 P003.1038;14398 R001.0378;14490 R001.0377"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-296719) 33554432, degreeTerms% "02415 1;02417 \
    -1;05946 -1;06992 -1;09040 -1;09467 -1;09067 -1;09486 -1;12209 -1;12281 -1;13102 -1;13382 -1;1\
    4037 -1;14313 -1;14050 -1;14326 -1;14398 -1;14490 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02415 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-767149) 33554432, degreeTerms% "02415 1;02416 \
    -1;12017 -1;12515 -1;13065 -1;13375 -1;13102 -2;13382 -2;14037 -2;14313 -2;14050 -1;14326 -1;1\
    4398 -1;14490 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02416 P003.1018;12017 P003.1053;12515 P003.1032;13065 P003.1044;13375 P003.1033;13102 P003.106\
    1;13382 P003.1034;14037 P003.1045;14313 P003.1035;13102 P003.1071;13382 P003.1036;14037 P003.1\
    046;14313 P003.1037;14050 P003.1052;14326 P003.1038;14398 R001.0378;14490 R001.0377"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03792


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1707271) 67108864, degreeTerms% "04689 1;04693 \
    -1;16175 -1;16667 -1;16669 -2;17913 -2;17916 -1;21619 -1;21751 -2;22480 -2;22481 -4;23166 -4;2\
    3168 -2;23481 -2;23610 -1;23910 -1;23911 -2;24095 -2;24097 -1;24131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04693 P003.1024;16175 R000.0309;16667 R000.0310;16669 R000.0311;17913 R000.0312;16669 R000.031\
    3;17913 R000.0314;17916 R000.0315;21619 R000.0316;21751 R000.0317;22480 R000.0318;22481 R000.0\
    319;23166 R001.0320;22481 R001.0321;23166 R001.0322;23168 R001.0323;23481 R001.0324;21751 R001\
    .0325;22480 R001.0326;22481 R001.0327;23166 R001.0328;22481 R001.0329;23166 R001.0330;23168 R0\
    01.0331;23481 R001.0332;23610 R001.0333;23910 R001.0334;23911 R001.0335;24095 R001.0336;23911 \
    R001.0337;24095 R001.0338;24097 R001.0339;24131 R001.0340"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (14599) 4194304, degreeTerms% "04689 1;04692 -1;1\
    6504 -1;16667 -1;17843 -2;17913 -2;21605 -1;21619 -1;22432 -2;22480 -2;23115 -4;23166 -4;2344\
    7 -2;23481 -2;23868 -1;23910 -1;24050 -2;24095 -2;24112 -1;24131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04692 P003.1024;16504 R001.0341;16667 R000.0310;17843 R001.0342;17913 R000.0312;17843 R001.034\
    3;17913 R000.0314;21605 R001.0344;21619 R000.0316;22432 R001.0345;22480 R000.0318;23115 R001.0\
    346;23166 R001.0320;23115 R001.0347;23166 R001.0322;23447 R001.0348;23481 R001.0324;22432 R001\
    .0349;22480 R001.0326;23115 R001.0350;23166 R001.0328;23115 R001.0351;23166 R001.0330;23447 R0\
    01.0352;23481 R001.0332;23868 R001.0353;23910 R001.0334;24050 R001.0354;24095 R001.0336;24050 \
    R001.0355;24095 R001.0338;24112 R001.0356;24131 R001.0340"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-39923) 67108864, degreeTerms% "04689 1;0469\
    1 -1;16506 -1;16669 -1;17843 -1;17913 -1;17847 -1;17916 -1;21605 -1;21619 -1;22433 -2;2248\
    1 -2;23115 -2;23166 -2;23117 -2;23168 -2;23447 -2;23481 -2;23869 -1;23911 -1;24050 -1;2409\
    5 -1;24052 -1;24097 -1;24112 -1;24131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04691 R001.0357;16506 R001.0358;16669 R000.0311;17843 R001.0342;17913 R000.0312;17847 R001.035\
    9;17916 R000.0315;21605 R001.0344;21619 R000.0316;22433 R001.0360;22481 R000.0319;23115 R001.0\
    346;23166 R001.0320;23117 R001.0361;23168 R001.0323;23447 R001.0348;23481 R001.0324;22433 R001\
    .0362;22481 R001.0327;23115 R001.0350;23166 R001.0328;23117 R001.0363;23168 R001.0331;23447 R0\
    01.0352;23481 R001.0332;23869 R001.0364;23911 R001.0335;24050 R001.0354;24095 R001.0336;24052 \
    R001.0365;24097 R001.0339;24112 R001.0356;24131 R001.0340"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-39923) 67108864, degreeTerms% "04689 1;0469\
    1 -1;16506 -1;16669 -1;17843 -1;17913 -1;17847 -1;17916 -1;21605 -1;21619 -1;22433 -2;2248\
    1 -2;23115 -2;23166 -2;23117 -2;23168 -2;23447 -2;23481 -2;23869 -1;23911 -1;24050 -1;2409\
    5 -1;24052 -1;24097 -1;24112 -1;24131 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04689 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-459045) 67108864, degreeTerms% "04689 1;04690 -\
    1;21684 -1;21751 -1;22432 -1;22480 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -1;23168 -1;23\
    447 -1;23481 -1;23589 -1;23610 -1;23868 -1;23910 -1;23869 -2;23911 -2;24050 -2;24095 -2;24052 \
    -1;24097 -1;24112 -1;24131 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04690 R001.0366;21684 R001.0367;21751 R000.0317;22432 R001.0345;22480 R000.0318;22433 R001.036\
    0;22481 R000.0319;23115 R001.0346;23166 R001.0320;22433 R001.0368;22481 R001.0321;23115 R001.0\
    347;23166 R001.0322;23117 R001.0361;23168 R001.0323;23447 R001.0348;23481 R001.0324;23589 R001\
    .0369;23610 R001.0333;23868 R001.0353;23910 R001.0334;23869 R001.0364;23911 R001.0335;24050 R0\
    01.0354;24095 R001.0336;23869 R001.0370;23911 R001.0337;24050 R001.0355;24095 R001.0338;24052 \
    R001.0365;24097 R001.0339;24112 R001.0356;24131 R001.0340"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-459045) 67108864, degreeTerms% "04689 1;04690 -\
    1;21684 -1;21751 -1;22432 -1;22480 -1;22433 -2;22481 -2;23115 -2;23166 -2;23117 -1;23168 -1;23\
    447 -1;23481 -1;23589 -1;23610 -1;23868 -1;23910 -1;23869 -2;23911 -2;24050 -2;24095 -2;24052 \
    -1;24097 -1;24112 -1;24131 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2727333) 33554432, degreeTerms% "00007 1;00008 \
    -1;00040 -1;00087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00008 P001.0469;00040 P001.0470;00087 P001.0443"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00007 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3272373) 33554432, degreeTerms% "00007 1;00010 \
    -1;00034 -1;00087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00010 P001.0469;00034 P001.0442;00087 P001.0443"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-6768003) 67108864, degreeTerms% "00032 1;00041 \
    -1;00131 -1;00296 -1;00415 -1;00599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00041 P001.0442;00131 P001.0471;00296 P001.0445;00415 P001.0472;00599 P001.0447"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-2320363) 33554432, degreeTerms% "00032 1;00035 \
    -1;00178 -1;00296 -1;00487 -1;00599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00035 P001.0442;00178 P001.0444;00296 P001.0445;00487 P001.0446;00599 P001.0447"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00032 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-936133) 16777216, degreeTerms% "00032 1;00033 \
    -1;00242 -1;00415 -1;00487 -1;00599 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00033 P001.0442;00242 P001.0450;00415 P001.0472;00487 P001.0446;00599 P001.0447"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (5703047) 67108864, degreeTerms% "00236 1;00246 \
    -1;00819 -1;01967 -1;01254 -1;02251 -1;01384 -1;02733 -1;02161 -1;03066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00246 P001.0464;00819 P001.0452;01254 P001.0453;01384 P001.0454;02161 P001.0455;01967 P001.045\
    6;02251 P001.0457;02733 P001.0458;03066 P001.0459"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3383303) 67108864, degreeTerms% "00236 1;0023\
    7 -1;01015 -1;01967 -1;01422 -1;02251 -1;02525 -1;02733 -1;02778 -1;03066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00237 P001.0464;01015 P001.0474;01967 P001.0456;01422 P001.0466;02251 P001.0457;02525 P001.047\
    3;02733 P001.0458;02778 P001.0463;03066 P001.0459"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3286239) 67108864, degreeTerms% "00236 1;0024\
    2 -1;00869 -1;01254 -1;01422 -1;02251 -1;01913 -1;02161 -1;02778 -1;03066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00242 P001.0464;00869 P001.0465;01254 P001.0453;01913 P001.0461;02161 P001.0455;01422 P001.046\
    6;02251 P001.0457;02778 P001.0463;03066 P001.0459"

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
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00236 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-806859) 4194304, degreeTerms% "00236 1;00239 -\
    1;01089 -1;01384 -1;02525 -1;02733 -1;01913 -1;02161 -1;02778 -1;03066 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00239 P001.0464;01089 P001.0460;01384 P001.0454;01913 P001.0461;02161 P001.0455;02525 P001.047\
    3;02733 P001.0458;02778 P001.0463;03066 P001.0459"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3810611) 67108864, degreeTerms% "00021 1;0002\
    4 -1;00173 -1;00285 -1;00477 -1;00582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00024 P001.0442;00173 P001.0444;00285 P001.0445;00477 P001.0446;00582 P001.0447"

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

end EN.Certificate.ReplayDegreeRows.Rows03792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03808


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-192285) 8388608, degreeTerms% "00021 1;0003\
    4 -1;00123 -1;00285 -1;00400 -1;00582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00034 P001.0442;00123 P001.0448;00285 P001.0445;00400 P001.0449;00582 P001.0447"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00021 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2760943) 33554432, degreeTerms% "00021 1;00022 \
    -1;00217 -1;00477 -1;00400 -1;00582 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00022 P001.0442;00217 P001.0450;00400 P001.0449;00477 P001.0446;00582 P001.0447"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (2179001) 67108864, degreeTerms% "00170 1;00175 -\
    1;00761 -1;01116 -1;01841 -1;02040 -1;01288 -1;02044 -1;02636 -1;03027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00175 P001.0464;00761 P002.0641;01116 P001.0453;01841 P002.0640;02040 P001.0455;01288 P001.046\
    6;02044 P001.0457;02636 P001.0463;03027 P001.0459"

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
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-512137) 67108864, degreeTerms% "00170 1;00178 -\
    1;00758 -1;01116 -1;01285 -1;02040 -1;01844 -1;02044 -1;02628 -1;03027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00178 P001.0451;00758 P001.0452;01116 P001.0453;01285 P001.0454;02040 P001.0455;01844 P001.045\
    6;02044 P001.0457;02628 P001.0458;03027 P001.0459"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2898971) 67108864, degreeTerms% "00170 1;00172 \
    -1;01010 -1;01841 -1;01285 -1;02040 -1;02520 -1;02636 -1;02628 -1;03027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00172 P001.0464;01010 P001.0460;01285 P001.0454;01841 P002.0640;02040 P001.0455;02520 P001.046\
    2;02628 P001.0458;02636 P001.0463;03027 P001.0459"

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
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00170 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1463553) 16777216, degreeTerms% "00170 1;00171 \
    -1;01013 -1;01288 -1;01844 -1;02044 -1;02520 -1;02636 -1;02628 -1;03027 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00171 P001.0464;01013 P001.0468;01844 P001.0456;01288 P001.0466;02044 P001.0457;02520 P001.046\
    2;02628 P001.0458;02636 P001.0463;03027 P001.0459"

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
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1735243) 33554432, degreeTerms% "01003 1;01006 \
    -1;04700 -1;05070 -1;05175 -1;05825 -1;07016 -1;08232 -1;08541 -1;08715 -1;07043 -1;08619 -1;0\
    8318 -1;08890 -1;09764 -1;09984 -1;10033 -1;10181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01006 P001.0608;04700 P001.0633;05070 P001.0611;05175 P001.0626;05825 P001.0612;07016 P001.063\
    4;08232 P001.0615;08541 P001.0628;08715 P001.0616;07043 P001.0635;08619 P001.0619;08318 P001.0\
    630;08890 P001.0620;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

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
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (20451) 33554432, degreeTerms% "01003 1;01015 -1;\
    03900 -1;05070 -1;04213 -1;05825 -1;05412 -1;08232 -1;06258 -1;08715 -1;06053 -1;08619 -1;0638\
    4 -1;08890 -1;09536 -1;09984 -1;09709 -1;10181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01015 P001.0608;03900 P001.0609;04213 P001.0610;05070 P001.0611;05825 P001.0612;05412 P001.061\
    3;06258 P001.0614;08232 P001.0615;08715 P001.0616;06053 P001.0617;06384 P001.0618;08619 P001.0\
    619;08890 P001.0620;09536 P001.0621;09709 P001.0622;09984 P001.0623;10181 P001.0624"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (900125) 67108864, degreeTerms% "01003 1;0101\
    0 -1;03952 -1;05175 -1;04213 -1;05825 -1;05970 -1;08541 -1;06258 -1;08715 -1;05480 -1;0831\
    8 -1;06384 -1;08890 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01010 P001.0608;03952 P001.0625;04213 P001.0610;05175 P001.0626;05825 P001.0612;05970 P001.062\
    7;06258 P001.0614;08541 P001.0628;08715 P001.0616;05480 P001.0629;06384 P001.0618;08318 P001.0\
    630;08890 P001.0620;09603 P001.0631;09709 P001.0622;10033 P001.0632;10181 P001.0624"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (494041) 67108864, degreeTerms% "01003 1;0100\
    5 -1;04939 -1;07016 -1;05412 -1;08232 -1;05970 -1;08541 -1;06258 -1;08715 -1;09494 -1;0976\
    4 -1;09536 -1;09984 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01005 P001.0608;04939 P001.0637;05412 P001.0613;05970 P001.0627;06258 P001.0614;07016 P001.063\
    4;08232 P001.0615;08541 P001.0628;08715 P001.0616;09494 P005.1611;09536 P001.0621;09603 P001.0\
    631;09709 P001.0622;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01003 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3660787) 33554432, degreeTerms% "01003 1;0\
    1004 -1;04988 -1;07043 -1;06053 -1;08619 -1;05480 -1;08318 -1;06384 -1;08890 -1;09494 -1;0\
    9764 -1;09536 -1;09984 -1;09603 -1;10033 -1;09709 -1;10181 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01004 P001.0608;04988 P001.0639;06053 P001.0617;05480 P001.0629;06384 P001.0618;07043 P001.063\
    5;08619 P001.0619;08318 P001.0630;08890 P001.0620;09494 P005.1611;09536 P001.0621;09603 P001.0\
    631;09709 P001.0622;09764 P001.0636;09984 P001.0623;10033 P001.0632;10181 P001.0624"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1142761) 16777216, degreeTerms% "00031 1;0004\
    0 -1;00130 -1;00295 -1;00412 -1;00598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00040 P001.0442;00130 P001.0448;00295 P001.0445;00412 P001.0449;00598 P001.0447"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-5716127) 67108864, degreeTerms% "00031 1;0003\
    4 -1;00177 -1;00295 -1;00486 -1;00598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00034 P001.0442;00177 P001.0444;00295 P001.0445;00486 P001.0582;00598 P001.0447"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00031 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-5784317) 33554432, degreeTerms% "00031 1;0003\
    2 -1;00236 -1;00412 -1;00486 -1;00598 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00032 P001.0442;00236 P001.0450;00412 P001.0449;00486 P001.0582;00598 P001.0447"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-843887) 33554432, degreeTerms% "00120 1;00131 \
    -1;00731 -1;00884 -1;00949 -1;01528 -1;00945 -1;01527 -1;01624 -1;01780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00131 P001.0448;00731 P001.0584;00884 P001.0585;00945 P001.0586;01527 P001.0587;00949 P001.058\
    8;01528 P001.0589;01624 P001.0590;01780 P001.0591"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2910579) 33554432, degreeTerms% "00120 1;00124 \
    -1;00757 -1;00884 -1;01280 -1;01528 -1;01279 -1;01527 -1;01699 -1;01780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00124 P001.0448;00757 P001.0596;00884 P001.0585;01279 P001.0597;01527 P001.0587;01280 P001.059\
    3;01528 P001.0589;01699 P001.0595;01780 P001.0591"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03824


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (148425) 16777216, degreeTerms% "00120 1;0012\
    1 -1;00814 -1;00949 -1;01280 -1;01528 -1;01376 -1;01624 -1;01699 -1;01780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00121 P001.0448;00814 P001.0592;00949 P001.0588;01280 P001.0593;01528 P001.0589;01376 P001.059\
    4;01624 P001.0590;01699 P001.0595;01780 P001.0591"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00120 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2481993) 67108864, degreeTerms% "00120 1;00122 \
    -1;00806 -1;00945 -1;01279 -1;01527 -1;01376 -1;01624 -1;01699 -1;01780 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00122 P001.0448;00806 P001.0598;00945 P001.0586;01279 P001.0597;01527 P001.0587;01376 P001.059\
    4;01624 P001.0590;01699 P001.0595;01780 P001.0591"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4335813) 67108864, degreeTerms% "00805 1;00819 \
    -1;03813 -1;04786 -1;04025 -1;05307 -1;04100 -1;05583 -1;04598 -1;06510 -1;04817 -1;07157 -1;0\
    5340 -1;07530 -1;05617 -1;07680 -1;06551 -1;08043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00819 P001.0452;03813 P001.0501;04025 P001.0502;04100 P001.0503;04598 P001.0504;04786 P001.048\
    6;05307 P001.0488;05583 P001.0490;06510 P001.0492;04817 P001.0505;05340 P001.0506;05617 P001.0\
    507;06551 P001.0508;07157 P001.0494;07530 P001.0496;07680 P001.0498;08043 P001.0500"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2186095) 67108864, degreeTerms% "00805 1;00807 \
    -1;04699 -1;04786 -1;05015 -1;05307 -1;05412 -1;05583 -1;06258 -1;06510 -1;07039 -1;07157 -1;0\
    7440 -1;07530 -1;07596 -1;07680 -1;07843 -1;08043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00807 P001.0452;04699 P001.0485;04786 P001.0486;05015 P001.0487;05307 P001.0488;05412 P001.048\
    9;05583 P001.0490;06258 P001.0491;06510 P001.0492;07039 P001.0493;07157 P001.0494;07440 P001.0\
    495;07530 P001.0496;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (663889) 33554432, degreeTerms% "00805 1;0081\
    4 -1;03884 -1;04025 -1;05015 -1;05307 -1;04516 -1;04598 -1;06258 -1;06510 -1;05045 -1;0534\
    0 -1;07440 -1;07530 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00814 P001.0452;03884 P001.0509;04025 P001.0502;04516 P001.0510;04598 P001.0504;05015 P001.048\
    7;05307 P001.0488;06258 P001.0491;06510 P001.0492;05045 P001.0511;05340 P001.0506;06299 P001.0\
    512;06551 P001.0508;07440 P001.0495;07530 P001.0496;07843 P001.0499;08043 P001.0500"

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
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-346677) 16777216, degreeTerms% "00805 1;00810 -\
    1;03924 -1;04100 -1;05412 -1;05583 -1;04516 -1;04598 -1;06258 -1;06510 -1;05450 -1;05617 -1;07\
    596 -1;07680 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00810 P001.0452;03924 P001.0513;04100 P001.0503;04516 P001.0510;04598 P001.0504;05412 P001.048\
    9;05583 P001.0490;06258 P001.0491;06510 P001.0492;05450 P001.0514;05617 P001.0507;06299 P001.0\
    512;06551 P001.0508;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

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
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00805 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-382305) 4194304, degreeTerms% "00805 1;0080\
    6 -1;04728 -1;04817 -1;07039 -1;07157 -1;05045 -1;05340 -1;07440 -1;07530 -1;05450 -1;0561\
    7 -1;07596 -1;07680 -1;06299 -1;06551 -1;07843 -1;08043 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00806 P001.0452;04728 P001.0515;04817 P001.0505;05045 P001.0511;05340 P001.0506;05450 P001.051\
    4;05617 P001.0507;06299 P001.0512;06551 P001.0508;07039 P001.0493;07157 P001.0494;07440 P001.0\
    495;07530 P001.0496;07596 P001.0497;07680 P001.0498;07843 P001.0499;08043 P001.0500"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (973533) 16777216, degreeTerms% "00167 1;0017\
    3 -1;00760 -1;01114 -1;01287 -1;02043 -1;01839 -1;02038 -1;02635 -1;03025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00173 P001.0464;00760 P001.0465;01114 P001.0453;01839 P001.0461;02038 P001.0455;01287 P001.046\
    6;02043 P001.0457;02635 P001.0463;03025 P001.0459"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-4644271) 67108864, degreeTerms% "00167 1;00177 \
    -1;00756 -1;01114 -1;01843 -1;02043 -1;01278 -1;02038 -1;02623 -1;03025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00177 P001.0451;00756 P001.0452;01114 P001.0453;01278 P001.0454;02038 P001.0455;01843 P001.045\
    6;02043 P001.0457;02623 P001.0458;03025 P001.0459"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4306797) 33554432, degreeTerms% "00167 1;00168 \
    -1;01012 -1;01287 -1;01843 -1;02043 -1;02516 -1;02635 -1;02623 -1;03025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00168 P001.0464;01012 P001.0468;01843 P001.0456;01287 P001.0466;02043 P001.0457;02516 P001.046\
    2;02623 P001.0458;02635 P001.0463;03025 P001.0459"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00167 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (5983851) 67108864, degreeTerms% "00167 1;00170 \
    -1;01003 -1;01839 -1;01278 -1;02038 -1;02516 -1;02635 -1;02623 -1;03025 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00170 P001.0464;01003 P001.0460;01278 P001.0454;01839 P001.0461;02038 P001.0455;02516 P001.046\
    2;02623 P001.0458;02635 P001.0463;03025 P001.0459"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3436151) 67108864, degreeTerms% "00750 1;0\
    0761 -1;03796 -1;03968 -1;04754 -1;05216 -1;04069 -1;04561 -1;05541 -1;06461 -1;04752 -1;0\
    5214 -1;07130 -1;07498 -1;05540 -1;06460 -1;07649 -1;08023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00761 P001.0452;03796 P004.1366;03968 P001.0502;04069 P001.0503;04561 P001.0504;04752 P001.048\
    6;05214 P001.0488;05540 P001.0490;06460 P001.0492;04754 R001.0380;05216 P001.0506;05541 P001.0\
    507;06461 P001.0508;07130 P001.0494;07498 P001.0496;07649 P001.0498;08023 P001.0500"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (42315) 33554432, degreeTerms% "00750 1;0075\
    7 -1;03874 -1;03968 -1;04992 -1;05216 -1;04493 -1;04561 -1;06209 -1;06461 -1;04991 -1;0521\
    4 -1;07408 -1;07498 -1;06208 -1;06460 -1;07823 -1;08023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00757 P001.0452;03874 P001.0509;03968 P001.0502;04493 P001.0510;04561 P001.0504;04991 P001.048\
    7;05214 P001.0488;06208 P001.0491;06460 P001.0492;04992 P001.0511;05216 P001.0506;06209 P001.0\
    512;06461 P001.0508;07408 P001.0495;07498 P001.0496;07823 P001.0499;08023 P001.0500"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1323) 262144, degreeTerms% "00750 1;00751 -1;04\
    698 -1;04754 -1;04992 -1;05216 -1;05411 -1;05541 -1;06209 -1;06461 -1;07012 -1;07130 -1;07408 \
    -1;07498 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00751 P001.0452;04698 P001.0515;04754 R001.0380;04992 P001.0511;05216 P001.0506;05411 P004.130\
    3;05541 P001.0507;06209 P001.0512;06461 P001.0508;07012 P001.0493;07130 P001.0494;07408 P001.0\
    495;07498 P001.0496;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (708587) 33554432, degreeTerms% "00750 1;00754 -\
    1;03898 -1;04069 -1;04493 -1;04561 -1;05411 -1;05541 -1;06209 -1;06461 -1;05410 -1;05540 -1;06\
    208 -1;06460 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00754 P001.0452;03898 P001.0513;04069 P001.0503;04493 P001.0510;04561 P001.0504;05410 P004.130\
    2;05540 P001.0490;06208 P001.0491;06460 P001.0492;05411 P004.1303;05541 P001.0507;06209 P001.0\
    512;06461 P001.0508;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00750 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2923213) 67108864, degreeTerms% "00750 1;0\
    0752 -1;04695 -1;04752 -1;04991 -1;05214 -1;07012 -1;07130 -1;07408 -1;07498 -1;05410 -1;0\
    5540 -1;06208 -1;06460 -1;07565 -1;07649 -1;07823 -1;08023 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00752 P001.0452;04695 P001.0522;04752 P001.0486;04991 P001.0487;05214 P001.0488;05410 P004.130\
    2;05540 P001.0490;06208 P001.0491;06460 P001.0492;07012 P001.0493;07130 P001.0494;07408 P001.0\
    495;07498 P001.0496;07565 P001.0497;07649 P001.0498;07823 P001.0499;08023 P001.0500"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03824
end
end
