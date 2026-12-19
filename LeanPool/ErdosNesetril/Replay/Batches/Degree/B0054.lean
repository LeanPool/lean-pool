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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013

public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P041

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0054 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03456


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-551099) 67108864, degreeTerms% "02006 1;02010 -\
    1;04814 -1;06188 -1;07120 -1;08837 -1;07172 -1;08886 -1;12000 -1;12131 -1;07241 -1;12356 -1;09\
    836 -1;12624 -1;09962 -1;12720 -1;13099 -1;13381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02010 P002.0921;04814 P002.0938;06188 P002.0923;07120 P002.0939;08837 P002.0925;07172 P002.094\
    0;08886 P002.0927;12000 P002.0941;12131 P002.0929;07241 R000.0232;12356 R000.0231;09836 P002.0\
    943;12624 P002.0933;09962 P002.0944;12720 P002.0935;13099 P002.0945;13381 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2213671) 67108864, degreeTerms% "02006 1;02009 \
    -1;05078 -1;06346 -1;07120 -1;08837 -1;08608 -1;09153 -1;12000 -1;12131 -1;09523 -1;12532 -1;0\
    9836 -1;12624 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02009 P002.0921;05078 P002.0947;06346 P002.0924;07120 P002.0939;08837 P002.0925;08608 P002.094\
    8;09153 P002.0928;12000 P002.0941;12131 P002.0929;09523 P003.0960;12532 P003.0963;09836 P002.0\
    943;12624 P002.0933;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-10919) 67108864, degreeTerms% "02006 1;0200\
    8 -1;05141 -1;06381 -1;07172 -1;08886 -1;08608 -1;09153 -1;12000 -1;12131 -1;09583 -1;1257\
    6 -1;09962 -1;12720 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02008 P002.0921;05141 P002.0956;06381 P002.0926;07172 P002.0940;08886 P002.0927;08608 P002.094\
    8;09153 P002.0928;12000 P002.0941;12131 P002.0929;09583 P002.0952;12576 P002.0934;09962 P002.0\
    944;12720 P002.0935;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-332179) 16777216, degreeTerms% "02006 1;02007 -\
    1;06046 -1;12306 -1;07241 -1;12356 -1;09523 -1;12532 -1;09836 -1;12624 -1;09583 -1;12576 -1;09\
    962 -1;12720 -1;12790 -1;13022 -1;13099 -1;13381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02007 P002.0921;06046 P002.0951;12306 P002.0955;07241 R000.0232;12356 R000.0231;09523 P003.096\
    0;12532 P003.0963;09836 P002.0943;12624 P002.0933;09583 P002.0952;12576 P002.0934;09962 P002.0\
    944;12720 P002.0935;12790 P002.0950;13022 P002.0936;13099 P002.0945;13381 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-831081) 67108864, degreeTerms% "04549 1;04554 -\
    1;16150 -1;16546 -1;16570 -1;17812 -1;16575 -1;17819 -1;17862 -1;21591 -1;21706 -2;22143 -2;22\
    221 -2;22805 -2;22224 -2;22807 -2;22952 -2;23326 -2;23524 -1;23646 -1;23686 -1;23772 -1;23688 \
    -1;23774 -1;23835 -1;23911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04554 P002.0922;16150 R000.0166;16546 R000.0167;16570 R000.0168;17812 R000.0169;16575 R000.017\
    0;17819 R000.0171;17862 R000.0172;21591 R000.0173;21706 R000.0174;22143 R000.0175;22221 R000.0\
    176;22805 R000.0177;22224 R000.0178;22807 R000.0179;22952 R000.0180;23326 R000.0181;21706 R000\
    .0182;22143 R000.0183;22221 R000.0184;22805 R000.0185;22224 R000.0186;22807 R000.0187;22952 R0\
    00.0188;23326 R000.0189;23524 R000.0190;23646 R000.0191;23686 R000.0192;23772 R000.0193;23688 \
    R000.0194;23774 R000.0195;23835 R000.0196;23911 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (269243) 67108864, degreeTerms% "04549 1;0455\
    3 -1;16411 -1;16546 -1;17744 -1;17812 -1;17747 -1;17819 -1;21568 -1;21591 -1;22106 -2;2214\
    3 -2;22750 -2;22805 -2;22752 -2;22807 -2;23278 -2;23326 -2;23625 -1;23646 -1;23724 -1;2377\
    2 -1;23726 -1;23774 -1;23869 -1;23911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04553 P002.0922;16411 R000.0198;16546 R000.0167;17744 R000.0199;17812 R000.0169;17747 R000.020\
    0;17819 R000.0171;21568 R000.0201;21591 R000.0173;22106 R000.0202;22143 R000.0175;22750 R000.0\
    203;22805 R000.0177;22752 R000.0204;22807 R000.0179;23278 R000.0205;23326 R000.0181;22106 R000\
    .0206;22143 R000.0183;22750 R000.0207;22805 R000.0185;22752 R000.0208;22807 R000.0187;23278 R0\
    00.0209;23326 R000.0189;23625 R000.0210;23646 R000.0191;23724 R000.0211;23772 R000.0193;23726 \
    R000.0212;23774 R000.0195;23869 R000.0213;23911 R000.0197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2689) 8388608, degreeTerms% "04549 1;04552 -1;16\
    428 -1;16570 -1;17744 -1;17812 -1;17778 -1;17862 -1;21568 -1;21591 -1;22176 -2;22221 -2;22750 \
    -2;22805 -2;22913 -2;22952 -2;23278 -2;23326 -2;23663 -1;23686 -1;23724 -1;23772 -1;23801 -1;2\
    3835 -1;23869 -1;23911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04552 P002.0922;16428 R000.0215;16570 R000.0168;17744 R000.0199;17812 R000.0169;17778 R000.021\
    6;17862 R000.0172;21568 R000.0201;21591 R000.0173;22176 R000.0217;22221 R000.0176;22750 R000.0\
    203;22805 R000.0177;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;22176 R000\
    .0219;22221 R000.0184;22750 R000.0207;22805 R000.0185;22913 R000.0220;22952 R000.0188;23278 R0\
    00.0209;23326 R000.0189;23663 R000.0221;23686 R000.0192;23724 R000.0211;23772 R000.0193;23801 \
    R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (150183) 8388608, degreeTerms% "04549 1;0455\
    1 -1;16433 -1;16575 -1;17747 -1;17819 -1;17778 -1;17862 -1;21568 -1;21591 -1;22179 -2;2222\
    4 -2;22752 -2;22807 -2;22913 -2;22952 -2;23278 -2;23326 -2;23665 -1;23688 -1;23726 -1;2377\
    4 -1;23801 -1;23835 -1;23869 -1;23911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04551 P002.0922;16433 R000.0230;16575 R000.0170;17747 R000.0200;17819 R000.0171;17778 R000.021\
    6;17862 R000.0172;21568 R000.0201;21591 R000.0173;22179 R000.0225;22224 R000.0178;22752 R000.0\
    204;22807 R000.0179;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;22179 R000\
    .0229;22224 R000.0186;22752 R000.0208;22807 R000.0187;22913 R000.0220;22952 R000.0188;23278 R0\
    00.0209;23326 R000.0189;23665 R000.0227;23688 R000.0194;23726 R000.0212;23774 R000.0195;23801 \
    R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.More.x4Mask633At3
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04549 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-391825) 67108864, degreeTerms% "04549 1;04550 -\
    1;21641 -1;21706 -1;22106 -1;22143 -1;22176 -1;22221 -1;22750 -1;22805 -1;22179 -1;22224 -1;22\
    752 -1;22807 -1;22913 -1;22952 -1;23278 -1;23326 -1;23499 -1;23524 -1;23625 -1;23646 -1;23663 \
    -1;23686 -1;23724 -1;23772 -1;23665 -1;23688 -1;23726 -1;23774 -1;23801 -1;23835 -1;23869 -1;2\
    3911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04550 R000.0223;21641 R000.0224;21706 R000.0174;22106 R000.0202;22143 R000.0175;22176 R000.021\
    7;22221 R000.0176;22750 R000.0203;22805 R000.0177;22179 R000.0225;22224 R000.0178;22752 R000.0\
    204;22807 R000.0179;22913 R000.0218;22952 R000.0180;23278 R000.0205;23326 R000.0181;23499 R000\
    .0226;23524 R000.0190;23625 R000.0210;23646 R000.0191;23663 R000.0221;23686 R000.0192;23724 R0\
    00.0211;23772 R000.0193;23665 R000.0227;23688 R000.0194;23726 R000.0212;23774 R000.0195;23801 \
    R000.0222;23835 R000.0196;23869 R000.0213;23911 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-391825) 67108864, degreeTerms% "04549 1;04550 -\
    1;21641 -1;21706 -1;22106 -1;22143 -1;22176 -1;22221 -1;22750 -1;22805 -1;22179 -1;22224 -1;22\
    752 -1;22807 -1;22913 -1;22952 -1;23278 -1;23326 -1;23499 -1;23524 -1;23625 -1;23646 -1;23663 \
    -1;23686 -1;23724 -1;23772 -1;23665 -1;23688 -1;23726 -1;23774 -1;23801 -1;23835 -1;23869 -1;2\
    3911 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-827149) 8388608, degreeTerms% "00070 1;00071 -\
    1;00459 -1;00585 -2;00678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00071 P001.0443;00459 P001.0483;00585 P001.0482;00585 P001.0479;00678 P001.0602"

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
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00070 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 \
    -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00075 P001.0603;00273 P001.0481;00525 P001.0604;00585 P001.0482;00678 P001.0602"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-136007) 33554432, degreeTerms% "00070 1;00075 \
    -1;00273 -1;00585 -1;00525 -1;00678 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1041505) 33554432, degreeTerms% "00448 1;0044\
    9 -1;02027 -1;02498 -1;02726 -2;03060 -2;03264 -1;03510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00449 P001.0481;02027 P001.0537;02498 P003.0965;02726 P001.0533;03060 P001.0528;02726 P001.058\
    1;03060 P001.0570;03264 P001.0534;03510 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-50125) 4194304, degreeTerms% "00448 1;0046\
    1 -1;00987 -1;02498 -1;01659 -2;03060 -2;02390 -1;03510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00461 P001.0481;00987 P001.0566;01659 P001.0524;01659 P001.0525;02390 P001.0526;02498 P003.096\
    5;03060 P001.0528;03060 P001.0570;03510 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-128823) 16777216, degreeTerms% "00448 1;00452 \
    -1;01167 -1;02726 -1;01659 -1;03060 -1;02204 -1;03264 -1;02390 -1;03510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00452 P001.0571;01167 P001.0531;01659 P001.0524;02204 P001.0532;02390 P001.0526;02726 P001.053\
    3;03060 P001.0528;03264 P001.0534;03510 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03472


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00448 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-128823) 16777216, degreeTerms% "00448 1;00452 -\
    1;01167 -1;02726 -1;01659 -1;03060 -1;02204 -1;03264 -1;02390 -1;03510 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00452 P001.0571;01167 P001.0531;01659 P001.0524;02204 P001.0532;02390 P001.0526;02726 P001.053\
    3;03060 P001.0528;03264 P001.0534;03510 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-2285033) 67108864, degreeTerms% "02023 1;02027 \
    -1;04559 -1;06206 -1;06367 -2;08907 -2;09146 -1;12136 -1;12330 -1;12410 -1;12570 -2;12738 -2;1\
    3028 -1;13387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02027 P002.0921;04559 P002.0922;06206 P002.0923;06367 P002.0924;08907 P002.0925;06367 P002.092\
    6;08907 P002.0927;09146 P002.0928;12136 P002.0929;12330 P002.0955;12410 R000.0231;12570 P003.0\
    963;12738 P002.0933;12570 P003.0964;12738 P002.0935;13028 P002.0936;13387 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1037865) 67108864, degreeTerms% "02023 1;02026 \
    -1;04850 -1;06206 -1;07193 -2;08907 -2;12012 -1;12136 -1;07293 -1;12410 -1;10011 -2;12738 -2;1\
    3136 -1;13387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02026 P002.0921;04850 P002.0938;06206 P002.0923;07193 P002.0939;08907 P002.0925;07193 P002.094\
    0;08907 P002.0927;12012 P002.0941;12136 P002.0929;07293 R000.0232;12410 R000.0231;10011 P002.0\
    943;12738 P002.0933;10011 P002.0944;12738 P002.0935;13136 P002.0945;13387 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-478343) 33554432, degreeTerms% "02023 1;02025 -\
    1;05113 -1;06367 -1;07193 -1;08907 -1;08601 -1;09146 -1;12012 -1;12136 -1;09577 -1;12570 -1;10\
    011 -1;12738 -1;12827 -1;13028 -1;13136 -1;13387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02025 P002.0946;05113 P002.0947;06367 P002.0924;07193 P002.0939;08907 P002.0925;08601 P002.094\
    8;09146 P002.0928;12012 P002.0941;12136 P002.0929;09577 P003.0960;12570 P003.0963;10011 P002.0\
    943;12738 P002.0933;12827 P002.0950;13028 P002.0936;13136 P002.0945;13387 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-478343) 33554432, degreeTerms% "02023 1;02025 -\
    1;05113 -1;06367 -1;07193 -1;08907 -1;08601 -1;09146 -1;12012 -1;12136 -1;09577 -1;12570 -1;10\
    011 -1;12738 -1;12827 -1;13028 -1;13136 -1;13387 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02023 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-146731) 16777216, degreeTerms% "02023 1;02024 -\
    1;06065 -1;12330 -1;07293 -1;12410 -1;09577 -2;12570 -2;10011 -2;12738 -2;12827 -1;13028 -1;13\
    136 -1;13387 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02024 P002.0921;06065 P002.0951;12330 P002.0955;07293 R000.0232;12410 R000.0231;09577 P003.096\
    0;12570 P003.0963;10011 P002.0943;12738 P002.0933;09577 P003.0962;12570 P003.0964;10011 P002.0\
    944;12738 P002.0935;12827 P002.0950;13028 P002.0936;13136 P002.0945;13387 P002.0937"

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
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-10361) 1048576, degreeTerms% "04555 1;04559 -1;\
    16151 -1;16549 -1;16573 -2;17822 -2;17861 -1;21592 -1;21707 -2;22144 -2;22223 -4;22808 -4;2295\
    1 -2;23327 -2;23525 -1;23647 -1;23687 -2;23775 -2;23836 -1;23912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04559 P002.0922;16151 R000.0166;16549 R000.0167;16573 R000.0168;17822 R000.0169;16573 R000.017\
    0;17822 R000.0171;17861 R000.0172;21592 R000.0173;21707 R000.0174;22144 R000.0175;22223 R000.0\
    176;22808 R000.0177;22223 R000.0178;22808 R000.0179;22951 R000.0180;23327 R000.0181;21707 R000\
    .0182;22144 R000.0183;22223 R000.0184;22808 R000.0185;22223 R000.0186;22808 R000.0187;22951 R0\
    00.0188;23327 R000.0189;23525 R000.0190;23647 R000.0191;23687 R000.0192;23775 R000.0193;23687 \
    R000.0194;23775 R000.0195;23836 R000.0196;23912 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-793467) 67108864, degreeTerms% "04555 1;04558 -\
    1;16414 -1;16549 -1;17749 -2;17822 -2;21570 -1;21592 -1;22107 -2;22144 -2;22753 -4;22808 -4;23\
    279 -2;23327 -2;23626 -1;23647 -1;23727 -2;23775 -2;23870 -1;23912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04558 P002.0922;16414 R000.0198;16549 R000.0167;17749 R000.0199;17822 R000.0169;17749 R000.020\
    0;17822 R000.0171;21570 R000.0201;21592 R000.0173;22107 R000.0202;22144 R000.0175;22753 R000.0\
    203;22808 R000.0177;22753 R000.0204;22808 R000.0179;23279 R000.0205;23327 R000.0181;22107 R000\
    .0206;22144 R000.0183;22753 R000.0207;22808 R000.0185;22753 R000.0208;22808 R000.0187;23279 R0\
    00.0209;23327 R000.0189;23626 R000.0210;23647 R000.0191;23727 R000.0211;23775 R000.0193;23727 \
    R000.0212;23775 R000.0195;23870 R000.0213;23912 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-294337) 67108864, degreeTerms% "04555 1;04557 -\
    1;16431 -1;16573 -1;17749 -1;17822 -1;17777 -1;17861 -1;21570 -1;21592 -1;22178 -2;22223 -2;22\
    753 -2;22808 -2;22912 -2;22951 -2;23279 -2;23327 -2;23664 -1;23687 -1;23727 -1;23775 -1;23802 \
    -1;23836 -1;23870 -1;23912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04557 R000.0214;16431 R000.0215;16573 R000.0168;17749 R000.0199;17822 R000.0169;17777 R000.021\
    6;17861 R000.0172;21570 R000.0201;21592 R000.0173;22178 R000.0217;22223 R000.0176;22753 R000.0\
    203;22808 R000.0177;22912 R000.0218;22951 R000.0180;23279 R000.0205;23327 R000.0181;22178 R000\
    .0219;22223 R000.0184;22753 R000.0207;22808 R000.0185;22912 R000.0220;22951 R000.0188;23279 R0\
    00.0209;23327 R000.0189;23664 R000.0221;23687 R000.0192;23727 R000.0211;23775 R000.0193;23802 \
    R000.0222;23836 R000.0196;23870 R000.0213;23912 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-294337) 67108864, degreeTerms% "04555 1;04557 -\
    1;16431 -1;16573 -1;17749 -1;17822 -1;17777 -1;17861 -1;21570 -1;21592 -1;22178 -2;22223 -2;22\
    753 -2;22808 -2;22912 -2;22951 -2;23279 -2;23327 -2;23664 -1;23687 -1;23727 -1;23775 -1;23802 \
    -1;23836 -1;23870 -1;23912 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04555 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (263829) 33554432, degreeTerms% "04555 1;04556 -\
    1;21642 -1;21707 -1;22107 -1;22144 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -1;22951 -1;23\
    279 -1;23327 -1;23500 -1;23525 -1;23626 -1;23647 -1;23664 -2;23687 -2;23727 -2;23775 -2;23802 \
    -1;23836 -1;23870 -1;23912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04556 R000.0223;21642 R000.0224;21707 R000.0174;22107 R000.0202;22144 R000.0175;22178 R000.021\
    7;22223 R000.0176;22753 R000.0203;22808 R000.0177;22178 R000.0225;22223 R000.0178;22753 R000.0\
    204;22808 R000.0179;22912 R000.0218;22951 R000.0180;23279 R000.0205;23327 R000.0181;23500 R000\
    .0226;23525 R000.0190;23626 R000.0210;23647 R000.0191;23664 R000.0221;23687 R000.0192;23727 R0\
    00.0211;23775 R000.0193;23664 R000.0227;23687 R000.0194;23727 R000.0212;23775 R000.0195;23802 \
    R000.0222;23836 R000.0196;23870 R000.0213;23912 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (263829) 33554432, degreeTerms% "04555 1;04556 -\
    1;21642 -1;21707 -1;22107 -1;22144 -1;22178 -2;22223 -2;22753 -2;22808 -2;22912 -1;22951 -1;23\
    279 -1;23327 -1;23500 -1;23525 -1;23626 -1;23647 -1;23664 -2;23687 -2;23727 -2;23775 -2;23802 \
    -1;23836 -1;23870 -1;23912 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-676005) 67108864, degreeTerms% "00582 1;00584 \
    -1;02048 -1;02799 -1;03028 -1;03344 -1;03109 -1;03530 -1;03608 -1;03707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00584 P001.0478;02048 P002.0780;02799 P002.0817;03028 P002.0770;03344 P002.0771;03109 P002.078\
    1;03530 P002.0813;03608 P002.0774;03707 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-104195) 4194304, degreeTerms% "00582 1;00600 -\
    1;01529 -1;02799 -1;01781 -1;03344 -1;02929 -1;03530 -1;03466 -1;03707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00600 P001.0478;01529 P002.0776;01781 P002.0769;02799 P002.0817;03344 P002.0771;02929 P002.082\
    0;03466 P002.0773;03530 P002.0813;03707 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-536455) 33554432, degreeTerms% "00582 1;00590 \
    -1;01666 -1;03028 -1;01781 -1;03344 -1;03057 -1;03608 -1;03466 -1;03707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00590 P001.0478;01666 P002.0768;01781 P002.0769;03028 P002.0770;03344 P002.0771;03057 P002.077\
    2;03466 P002.0773;03608 P002.0774;03707 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00582 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-823427) 33554432, degreeTerms% "00582 1;00583 \
    -1;02244 -1;03109 -1;02929 -1;03530 -1;03057 -1;03608 -1;03466 -1;03707 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00583 P001.0478;02244 P002.0814;02929 P002.0820;03057 P002.0772;03466 P002.0773;03109 P002.078\
    1;03530 P002.0813;03608 P002.0774;03707 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03488


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-149205) 67108864, degreeTerms% "02043 1;02048 -\
    1;04565 -1;06409 -1;06465 -1;08914 -1;06661 -1;09183 -1;09223 -1;12142 -1;12377 -1;12649 -1;12\
    677 -1;13419 -1;12880 -1;13667 -1;13728 -1;14246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02048 P003.0966;04565 P003.0967;06409 P003.0968;06465 P003.0969;08914 P003.0970;06661 P003.097\
    1;09183 P003.0972;09223 P003.0973;12142 P003.0974;12377 P003.0975;12649 P003.0976;12677 P003.0\
    977;13419 P003.0978;12880 P003.0979;13667 P003.0980;13728 P003.0981;14246 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1436517) 67108864, degreeTerms% "02043 1;02047 \
    -1;05218 -1;06409 -1;07500 -1;08914 -1;08662 -1;09183 -1;12024 -1;12142 -1;09858 -1;12649 -1;1\
    0998 -1;13419 -1;13464 -1;13667 -1;13970 -1;14246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02047 P003.0966;05218 P003.0983;06409 P003.0968;07500 P003.0984;08914 P003.0970;08662 P003.098\
    5;09183 P003.0972;12024 P003.0986;12142 P003.0974;09858 P003.0987;12649 P003.0976;10998 P003.0\
    988;13419 P003.0978;13464 P003.0989;13667 P003.0980;13970 P003.0990;14246 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1690163) 67108864, degreeTerms% "02043 1;02046 \
    -1;05372 -1;06465 -1;07500 -1;08914 -1;08718 -1;09223 -1;12024 -1;12142 -1;09984 -1;12677 -1;1\
    0998 -1;13419 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02046 P003.0966;05372 P003.0991;06465 P003.0969;07500 P003.0984;08914 P003.0970;08718 P003.099\
    2;09223 P003.0973;12024 P003.0986;12142 P003.0974;09984 P003.0993;12677 P003.0977;10998 P003.0\
    988;13419 P003.0978;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1022067) 67108864, degreeTerms% "02043 1;02045 \
    -1;05827 -1;06661 -1;08662 -1;09183 -1;08718 -1;09223 -1;12024 -1;12142 -1;12752 -1;12880 -1;1\
    3464 -1;13667 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02045 P003.0966;05827 P003.0995;06661 P003.0971;08662 P003.0985;09183 P003.0972;08718 P003.099\
    2;09223 P003.0973;12024 P003.0986;12142 P003.0974;12752 P003.0996;12880 P003.0979;13464 P003.0\
    989;13667 P003.0980;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02043 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-503279) 33554432, degreeTerms% "02043 1;02044 -\
    1;08619 -1;12377 -1;09858 -1;12649 -1;09984 -1;12677 -1;10998 -1;13419 -1;12752 -1;12880 -1;13\
    464 -1;13667 -1;13525 -1;13728 -1;13970 -1;14246 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02044 P003.0966;08619 P003.0997;12377 P003.0975;09858 P003.0987;12649 P003.0976;09984 P003.099\
    3;12677 P003.0977;10998 P003.0988;13419 P003.0978;12752 P003.0996;12880 P003.0979;13464 P003.0\
    989;13667 P003.0980;13525 P003.0994;13728 P003.0981;13970 P003.0990;14246 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-542853) 33554432, degreeTerms% "04560 1;04565 -\
    1;16152 -1;16579 -1;16587 -1;17823 -1;16616 -1;17867 -1;17873 -1;21593 -1;21715 -2;22281 -2;22\
    290 -2;22851 -2;22365 -2;23021 -2;23031 -2;23379 -2;23553 -1;23737 -1;23745 -1;23937 -1;23810 \
    -1;23989 -1;23998 -1;24084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04565 P003.0967;16152 R000.0237;16579 R000.0238;16587 R000.0239;17823 R000.0240;16616 R000.024\
    1;17867 R000.0242;17873 R000.0243;21593 R000.0244;21715 R000.0245;22281 R000.0246;22290 R000.0\
    247;22851 R000.0248;22365 R000.0249;23021 R000.0250;23031 R000.0251;23379 R000.0252;21715 R000\
    .0253;22281 R000.0254;22290 R000.0255;22851 R000.0256;22365 R000.0257;23021 R000.0258;23031 R0\
    00.0259;23379 R000.0260;23553 R000.0261;23737 R000.0262;23745 R000.0263;23937 R000.0264;23810 \
    R000.0265;23989 R000.0266;23998 R000.0267;24084 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1165985) 67108864, degreeTerms% "04560 1;04564 -\
    1;16437 -1;16579 -1;17751 -1;17823 -1;17786 -1;17867 -1;21572 -1;21593 -1;22226 -2;22281 -2;22\
    809 -2;22851 -2;22955 -2;23021 -2;23328 -2;23379 -2;23689 -1;23737 -1;23913 -1;23937 -1;23956 \
    -1;23989 -1;24039 -1;24084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04564 P003.0967;16437 R000.0269;16579 R000.0238;17751 R000.0270;17823 R000.0240;17786 R000.027\
    1;17867 R000.0242;21572 R000.0272;21593 R000.0244;22226 R000.0273;22281 R000.0246;22809 R000.0\
    274;22851 R000.0248;22955 R000.0275;23021 R000.0250;23328 R000.0276;23379 R000.0252;22226 R000\
    .0277;22281 R000.0254;22809 R000.0278;22851 R000.0256;22955 R000.0279;23021 R000.0258;23328 R0\
    00.0280;23379 R000.0260;23689 R000.0281;23737 R000.0262;23913 R000.0282;23937 R000.0264;23956 \
    R000.0283;23989 R000.0266;24039 R000.0284;24084 R000.0268"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (184707) 16777216, degreeTerms% "04560 1;0456\
    3 -1;16444 -1;16587 -1;17751 -1;17823 -1;17794 -1;17873 -1;21572 -1;21593 -1;22235 -2;2229\
    0 -2;22809 -2;22851 -2;22965 -2;23031 -2;23328 -2;23379 -2;23697 -1;23745 -1;23913 -1;2393\
    7 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04563 P003.0967;16444 R000.0285;16587 R000.0239;17751 R000.0270;17823 R000.0240;17794 R000.028\
    6;17873 R000.0243;21572 R000.0272;21593 R000.0244;22235 R000.0287;22290 R000.0247;22809 R000.0\
    274;22851 R000.0248;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;22235 R000\
    .0289;22290 R000.0255;22809 R000.0278;22851 R000.0256;22965 R000.0290;23031 R000.0259;23328 R0\
    00.0280;23379 R000.0260;23697 R000.0291;23745 R000.0263;23913 R000.0282;23937 R000.0264;23965 \
    R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-149747) 8388608, degreeTerms% "04560 1;0456\
    2 -1;16466 -1;16616 -1;17786 -1;17867 -1;17794 -1;17873 -1;21572 -1;21593 -1;22326 -2;2236\
    5 -2;22955 -2;23021 -2;22965 -2;23031 -2;23328 -2;23379 -2;23776 -1;23810 -1;23956 -1;2398\
    9 -1;23965 -1;23998 -1;24039 -1;24084 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04562 P003.0967;16466 R000.0293;16616 R000.0241;17786 R000.0271;17867 R000.0242;17794 R000.028\
    6;17873 R000.0243;21572 R000.0272;21593 R000.0244;22326 R000.0294;22365 R000.0249;22955 R000.0\
    275;23021 R000.0250;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;22326 R000\
    .0295;22365 R000.0257;22955 R000.0279;23021 R000.0258;22965 R000.0290;23031 R000.0259;23328 R0\
    00.0280;23379 R000.0260;23776 R000.0296;23810 R000.0265;23956 R000.0283;23989 R000.0266;23965 \
    R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04560 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2205) 4194304, degreeTerms% "04560 1;04561 -1;21\
    649 -1;21715 -1;22226 -1;22281 -1;22235 -1;22290 -1;22809 -1;22851 -1;22326 -1;22365 -1;22955 \
    -1;23021 -1;22965 -1;23031 -1;23328 -1;23379 -1;23526 -1;23553 -1;23689 -1;23737 -1;23697 -1;2\
    3745 -1;23913 -1;23937 -1;23776 -1;23810 -1;23956 -1;23989 -1;23965 -1;23998 -1;24039 -1;2408\
    4 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04561 R000.0297;21649 R000.0298;21715 R000.0245;22226 R000.0273;22281 R000.0246;22235 R000.028\
    7;22290 R000.0247;22809 R000.0274;22851 R000.0248;22326 R000.0294;22365 R000.0249;22955 R000.0\
    275;23021 R000.0250;22965 R000.0288;23031 R000.0251;23328 R000.0276;23379 R000.0252;23526 R000\
    .0299;23553 R000.0261;23689 R000.0281;23737 R000.0262;23697 R000.0291;23745 R000.0263;23913 R0\
    00.0282;23937 R000.0264;23776 R000.0296;23810 R000.0265;23956 R000.0283;23989 R000.0266;23965 \
    R000.0292;23998 R000.0267;24039 R000.0284;24084 R000.0268"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2205) 4194304, degreeTerms% "04560 1;04561 \
    -1;21649 -1;21715 -1;22226 -1;22281 -1;22235 -1;22290 -1;22809 -1;22851 -1;22326 -1;22365 \
    -1;22955 -1;23021 -1;22965 -1;23031 -1;23328 -1;23379 -1;23526 -1;23553 -1;23689 -1;23737 \
    -1;23697 -1;23745 -1;23913 -1;23937 -1;23776 -1;23810 -1;23956 -1;23989 -1;23965 -1;23998 \
    -1;24039 -1;24084 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-3723559) 67108864, degreeTerms% "00641 1;0064\
    3 -1;02064 -1;02875 -2;03402 -1;03125 -1;03575 -2;03735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00643 P001.0478;02064 P002.0780;02875 P002.0817;02875 P002.0821;03402 P002.0771;03125 P002.078\
    1;03575 P002.0813;03575 P002.0822;03735 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-249281) 4194304, degreeTerms% "00641 1;00649 -\
    1;01587 -1;02875 -1;01813 -1;03402 -1;03005 -1;03575 -1;03482 -1;03735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00649 P003.0998;01587 P002.0776;01813 P002.0769;02875 P002.0817;03402 P002.0771;03005 P002.082\
    0;03482 P002.0773;03575 P002.0813;03735 P002.0775"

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

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-249281) 4194304, degreeTerms% "00641 1;00649 -\
    1;01587 -1;02875 -1;01813 -1;03402 -1;03005 -1;03575 -1;03482 -1;03735 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00641 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-6339641) 67108864, degreeTerms% "00641 1;0064\
    2 -1;02265 -1;03125 -1;03005 -2;03575 -2;03482 -1;03735 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00642 P001.0478;02265 P002.0814;03005 P002.0820;03005 P002.0829;03482 P002.0773;03125 P002.078\
    1;03575 P002.0813;03575 P002.0822;03735 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-523685) 33554432, degreeTerms% "02060 1;02064 \
    -1;04570 -1;06416 -2;08920 -1;06667 -1;09190 -2;12148 -1;12382 -1;12656 -2;13425 -1;12886 -1;1\
    3674 -2;14252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02064 P003.0966;04570 P003.0967;06416 P003.0968;06416 P003.0969;08920 P003.0970;06667 P003.097\
    1;09190 P003.0972;09190 P003.0973;12148 P003.0974;12382 P003.0975;12656 P003.0999;12656 P003.0\
    977;13425 P003.1000;12886 P003.0979;13674 P003.0980;13674 P003.0981;14252 P003.0982"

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

end EN.Certificate.ReplayDegreeRows.Rows03488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03504


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1022613) 33554432, degreeTerms% "02060 1;02063 \
    -1;05246 -1;06416 -1;07513 -1;08920 -1;08669 -1;09190 -1;12029 -1;12148 -1;09879 -1;12656 -1;1\
    1018 -1;13425 -1;13471 -1;13674 -1;13976 -1;14252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02063 P003.1001;05246 P003.0983;06416 P003.0968;07513 P003.0984;08920 P003.0970;08669 P003.098\
    5;09190 P003.0972;12029 P003.0986;12148 P003.0974;09879 P003.0987;12656 P003.0999;11018 P003.0\
    988;13425 P003.1000;13471 P003.0989;13674 P003.0980;13976 P003.0990;14252 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1022613) 33554432, degreeTerms% "02060 1;02063 \
    -1;05246 -1;06416 -1;07513 -1;08920 -1;08669 -1;09190 -1;12029 -1;12148 -1;09879 -1;12656 -1;1\
    1018 -1;13425 -1;13471 -1;13674 -1;13976 -1;14252 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2468759) 67108864, degreeTerms% "02060 1;02062 \
    -1;05833 -1;06667 -1;08669 -2;09190 -2;12029 -1;12148 -1;12758 -1;12886 -1;13471 -2;13674 -2;1\
    3976 -1;14252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02062 P003.0966;05833 P003.0995;06667 P003.0971;08669 P003.0985;09190 P003.0972;08669 P003.099\
    2;09190 P003.0973;12029 P003.0986;12148 P003.0974;12758 P003.0996;12886 P003.0979;13471 P003.0\
    989;13674 P003.0980;13471 P003.0994;13674 P003.0981;13976 P003.0990;14252 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02060 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-3286253) 67108864, degreeTerms% "02060 1;02061 \
    -1;08633 -1;12382 -1;09879 -2;12656 -2;11018 -1;13425 -1;12758 -1;12886 -1;13471 -2;13674 -2;1\
    3976 -1;14252 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02061 P003.0966;08633 P003.0997;12382 P003.0975;09879 P003.0987;12656 P003.0999;09879 P003.099\
    3;12656 P003.0977;11018 P003.0988;13425 P003.1000;12758 P003.0996;12886 P003.0979;13471 P003.0\
    989;13674 P003.0980;13471 P003.0994;13674 P003.0981;13976 P003.0990;14252 P003.0982"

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
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2234495) 67108864, degreeTerms% "04566 1;04570 \
    -1;16153 -1;16580 -2;17824 -1;16617 -1;17868 -2;21594 -1;21716 -2;22282 -4;22852 -2;22366 -2;2\
    3022 -4;23380 -2;23554 -1;23738 -2;23938 -1;23811 -1;23990 -2;24085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04570 P003.0967;16153 R000.0237;16580 R000.0238;16580 R000.0239;17824 R000.0240;16617 R000.024\
    1;17868 R000.0242;17868 R000.0243;21594 R000.0244;21716 R000.0245;22282 R000.0246;22282 R000.0\
    247;22852 R000.0248;22366 R000.0249;23022 R000.0250;23022 R000.0251;23380 R000.0252;21716 R000\
    .0253;22282 R000.0254;22282 R000.0255;22852 R000.0256;22366 R000.0257;23022 R000.0258;23022 R0\
    00.0259;23380 R000.0260;23554 R000.0261;23738 R000.0262;23738 R000.0263;23938 R000.0264;23811 \
    R000.0265;23990 R000.0266;23990 R000.0267;24085 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (36419) 67108864, degreeTerms% "04566 1;0456\
    9 -1;16438 -1;16580 -1;17752 -1;17824 -1;17787 -1;17868 -1;21573 -1;21594 -1;22227 -2;2228\
    2 -2;22810 -2;22852 -2;22956 -2;23022 -2;23329 -2;23380 -2;23690 -1;23738 -1;23914 -1;2393\
    8 -1;23957 -1;23990 -1;24040 -1;24085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04569 R000.0300;16438 R000.0269;16580 R000.0238;17752 R000.0270;17824 R000.0240;17787 R000.027\
    1;17868 R000.0242;21573 R000.0272;21594 R000.0244;22227 R000.0273;22282 R000.0246;22810 R000.0\
    274;22852 R000.0248;22956 R000.0275;23022 R000.0250;23329 R000.0276;23380 R000.0252;22227 R000\
    .0277;22282 R000.0254;22810 R000.0278;22852 R000.0256;22956 R000.0279;23022 R000.0258;23329 R0\
    00.0280;23380 R000.0260;23690 R000.0281;23738 R000.0262;23914 R000.0282;23938 R000.0264;23957 \
    R000.0283;23990 R000.0266;24040 R000.0284;24085 R000.0268"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (36419) 67108864, degreeTerms% "04566 1;0456\
    9 -1;16438 -1;16580 -1;17752 -1;17824 -1;17787 -1;17868 -1;21573 -1;21594 -1;22227 -2;2228\
    2 -2;22810 -2;22852 -2;22956 -2;23022 -2;23329 -2;23380 -2;23690 -1;23738 -1;23914 -1;2393\
    8 -1;23957 -1;23990 -1;24040 -1;24085 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-131451) 4194304, degreeTerms% "04566 1;0456\
    8 -1;16467 -1;16617 -1;17787 -2;17868 -2;21573 -1;21594 -1;22327 -2;22366 -2;22956 -4;2302\
    2 -4;23329 -2;23380 -2;23777 -1;23811 -1;23957 -2;23990 -2;24040 -1;24085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04568 P003.0967;16467 R000.0293;16617 R000.0241;17787 R000.0271;17868 R000.0242;17787 R000.028\
    6;17868 R000.0243;21573 R000.0272;21594 R000.0244;22327 R000.0294;22366 R000.0249;22956 R000.0\
    275;23022 R000.0250;22956 R000.0288;23022 R000.0251;23329 R000.0276;23380 R000.0252;22327 R000\
    .0295;22366 R000.0257;22956 R000.0279;23022 R000.0258;22956 R000.0290;23022 R000.0259;23329 R0\
    00.0280;23380 R000.0260;23777 R000.0296;23811 R000.0265;23957 R000.0283;23990 R000.0266;23957 \
    R000.0292;23990 R000.0267;24040 R000.0284;24085 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04566 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1592479) 67108864, degreeTerms% "04566 1;04567 -\
    1;21650 -1;21716 -1;22227 -2;22282 -2;22810 -1;22852 -1;22327 -1;22366 -1;22956 -2;23022 -2;23\
    329 -1;23380 -1;23527 -1;23554 -1;23690 -2;23738 -2;23914 -1;23938 -1;23777 -1;23811 -1;23957 \
    -2;23990 -2;24040 -1;24085 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04567 R000.0297;21650 R000.0298;21716 R000.0245;22227 R000.0273;22282 R000.0246;22227 R000.028\
    7;22282 R000.0247;22810 R000.0274;22852 R000.0248;22327 R000.0294;22366 R000.0249;22956 R000.0\
    275;23022 R000.0250;22956 R000.0288;23022 R000.0251;23329 R000.0276;23380 R000.0252;23527 R000\
    .0299;23554 R000.0261;23690 R000.0281;23738 R000.0262;23690 R000.0291;23738 R000.0263;23914 R0\
    00.0282;23938 R000.0264;23777 R000.0296;23811 R000.0265;23957 R000.0283;23990 R000.0266;23957 \
    R000.0292;23990 R000.0267;24040 R000.0284;24085 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1592479) 67108864, degreeTerms% "04566 1;04567 -\
    1;21650 -1;21716 -1;22227 -2;22282 -2;22810 -1;22852 -1;22327 -1;22366 -1;22956 -2;23022 -2;23\
    329 -1;23380 -1;23527 -1;23554 -1;23690 -2;23738 -2;23914 -1;23938 -1;23777 -1;23811 -1;23957 \
    -2;23990 -2;24040 -1;24085 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (984613) 67108864, degreeTerms% "02080 1;02085 -\
    1;04577 -1;06430 -1;06479 -1;08934 -1;06681 -1;09196 -1;09236 -1;12154 -1;12347 -1;12663 -1;12\
    684 -1;13432 -1;12893 -1;13681 -1;13735 -1;14259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02085 P003.0966;04577 P003.0967;06430 P003.0968;06479 P003.0969;08934 P003.0970;06681 P003.097\
    1;09196 P003.0972;09236 P003.0973;12154 P003.0974;12347 P003.0975;12663 P003.0999;12684 P003.0\
    977;13432 P003.1000;12893 P003.0979;13681 P003.0980;13735 P003.0981;14259 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-20553) 2097152, degreeTerms% "02080 1;0208\
    4 -1;05253 -1;06430 -1;07525 -1;08934 -1;08676 -1;09196 -1;12035 -1;12154 -1;09893 -1;1266\
    3 -1;11036 -1;13432 -1;13478 -1;13681 -1;13983 -1;14259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02084 P003.0966;05253 P003.0983;06430 P003.0968;07525 P003.0984;08934 P003.0970;08676 P003.098\
    5;09196 P003.0972;12035 P003.0986;12154 P003.0974;09893 P003.0987;12663 P003.0999;11036 P003.0\
    988;13432 P003.1000;13478 P003.0989;13681 P003.0980;13983 P003.0990;14259 P003.0982"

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

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1925595) 67108864, degreeTerms% "02080 1;0\
    2083 -1;05379 -1;06479 -1;07525 -1;08934 -1;08725 -1;09236 -1;12035 -1;12154 -1;09998 -1;1\
    2684 -1;11036 -1;13432 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02083 P003.0966;05379 P003.0991;06479 P003.0969;07525 P003.0984;08934 P003.0970;08725 P003.099\
    2;09236 P003.0973;12035 P003.0986;12154 P003.0974;09998 P003.0993;12684 P003.0977;11036 P003.0\
    988;13432 P003.1000;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2103271) 33554432, degreeTerms% "02080 1;0\
    2082 -1;05840 -1;06681 -1;08676 -1;09196 -1;08725 -1;09236 -1;12035 -1;12154 -1;12765 -1;1\
    2893 -1;13478 -1;13681 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02082 P003.0966;05840 P003.0995;06681 P003.0971;08676 P003.0985;09196 P003.0972;08725 P003.099\
    2;09236 P003.0973;12035 P003.0986;12154 P003.0974;12765 P003.0996;12893 P003.0979;13478 P003.0\
    989;13681 P003.0980;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02080 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-343281) 33554432, degreeTerms% "02080 1;02081 \
    -1;08559 -1;12347 -1;09893 -1;12663 -1;09998 -1;12684 -1;11036 -1;13432 -1;12765 -1;12893 -1;1\
    3478 -1;13681 -1;13532 -1;13735 -1;13983 -1;14259 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02081 P003.0966;08559 P003.0997;12347 P003.0975;09893 P003.0987;12663 P003.0999;09998 P003.099\
    3;12684 P003.0977;11036 P003.0988;13432 P003.1000;12765 P003.0996;12893 P003.0979;13478 P003.0\
    989;13681 P003.0980;13532 P003.0994;13735 P003.0981;13983 P003.0990;14259 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2113041) 67108864, degreeTerms% "04571 1;0\
    4577 -1;16154 -1;16582 -1;16589 -1;17826 -1;16619 -1;17869 -1;17875 -1;21595 -1;21709 -1;2\
    2283 -1;22291 -1;22853 -1;22367 -1;23023 -1;23032 -1;23381 -1;21717 -1;22284 -1;22292 -1;2\
    2854 -1;22368 -1;23024 -1;23033 -1;23382 -1;23555 -1;23739 -1;23746 -1;23939 -1;23812 -1;2\
    3991 -1;23999 -1;24086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04577 P003.0967;16154 R000.0237;16582 R000.0238;16589 R000.0239;17826 R000.0240;16619 R000.024\
    1;17869 R000.0242;17875 R000.0243;21595 R000.0244;21709 R000.0245;22283 R000.0246;22291 R000.0\
    247;22853 R000.0248;22367 R000.0249;23023 R000.0250;23032 R000.0251;23381 R000.0252;21717 R000\
    .0253;22284 R000.0254;22292 R000.0255;22854 R000.0256;22368 R000.0257;23024 R000.0258;23033 R0\
    00.0259;23382 R000.0260;23555 R000.0261;23739 R000.0262;23746 R000.0263;23939 R000.0264;23812 \
    R000.0265;23991 R000.0266;23999 R000.0267;24086 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03504
end
end

/- ENReplay.Batches.Degree.B0055 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03520


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-31417) 33554432, degreeTerms% "04571 1;0457\
    6 -1;16439 -1;16582 -1;17753 -1;17826 -1;17788 -1;17869 -1;21574 -1;21595 -1;22228 -1;2228\
    3 -1;22811 -1;22853 -1;22957 -1;23023 -1;23330 -1;23381 -1;22229 -1;22284 -1;22812 -1;2285\
    4 -1;22958 -1;23024 -1;23331 -1;23382 -1;23691 -1;23739 -1;23915 -1;23939 -1;23958 -1;2399\
    1 -1;24041 -1;24086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04576 P003.0967;16439 R000.0269;16582 R000.0238;17753 R000.0270;17826 R000.0240;17788 R000.027\
    1;17869 R000.0242;21574 R000.0272;21595 R000.0244;22228 R000.0273;22283 R000.0246;22811 R000.0\
    274;22853 R000.0248;22957 R000.0275;23023 R000.0250;23330 R000.0276;23381 R000.0252;22229 R000\
    .0277;22284 R000.0254;22812 R000.0278;22854 R000.0256;22958 R000.0279;23024 R000.0258;23331 R0\
    00.0280;23382 R000.0260;23691 R000.0281;23739 R000.0262;23915 R000.0282;23939 R000.0264;23958 \
    R000.0283;23991 R000.0266;24041 R000.0284;24086 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-113975) 16777216, degreeTerms% "04571 1;04575 -\
    1;16445 -1;16589 -1;17753 -1;17826 -1;17795 -1;17875 -1;21574 -1;21595 -1;22236 -1;22291 -1;22\
    811 -1;22853 -1;22966 -1;23032 -1;23330 -1;23381 -1;22237 -1;22292 -1;22812 -1;22854 -1;22967 \
    -1;23033 -1;23331 -1;23382 -1;23698 -1;23746 -1;23915 -1;23939 -1;23966 -1;23999 -1;24041 -1;2\
    4086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04575 P003.0967;16445 R000.0285;16589 R000.0239;17753 R000.0270;17826 R000.0240;17795 R000.028\
    6;17875 R000.0243;21574 R000.0272;21595 R000.0244;22236 R000.0287;22291 R000.0247;22811 R000.0\
    274;22853 R000.0248;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;22237 R000\
    .0289;22292 R000.0255;22812 R000.0278;22854 R000.0256;22967 R000.0290;23033 R000.0259;23331 R0\
    00.0280;23382 R000.0260;23698 R000.0291;23746 R000.0263;23915 R000.0282;23939 R000.0264;23966 \
    R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1346987) 33554432, degreeTerms% "04571 1;04574 -\
    1;16468 -1;16619 -1;17788 -1;17869 -1;17795 -1;17875 -1;21574 -1;21595 -1;22328 -1;22367 -1;22\
    957 -1;23023 -1;22966 -1;23032 -1;23330 -1;23381 -1;22329 -1;22368 -1;22958 -1;23024 -1;22967 \
    -1;23033 -1;23331 -1;23382 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;23999 -1;24041 -1;2\
    4086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04574 P003.0967;16468 R000.0293;16619 R000.0241;17788 R000.0271;17869 R000.0242;17795 R000.028\
    6;17875 R000.0243;21574 R000.0272;21595 R000.0244;22328 R000.0294;22367 R000.0249;22957 R000.0\
    275;23023 R000.0250;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;22329 R000\
    .0295;22368 R000.0257;22958 R000.0279;23024 R000.0258;22967 R000.0290;23033 R000.0259;23331 R0\
    00.0280;23382 R000.0260;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 \
    R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (868423) 67108864, degreeTerms% "04571 1;0457\
    3 -1;21644 -1;21709 -1;22228 -1;22283 -1;22236 -1;22291 -1;22811 -1;22853 -1;22328 -1;2236\
    7 -1;22957 -1;23023 -1;22966 -1;23032 -1;23330 -1;23381 -1;23528 -1;23555 -1;23691 -1;2373\
    9 -1;23698 -1;23746 -1;23915 -1;23939 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;2399\
    9 -1;24041 -1;24086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04573 P003.0967;21644 R000.0298;21709 R000.0245;22228 R000.0273;22283 R000.0246;22236 R000.028\
    7;22291 R000.0247;22811 R000.0274;22853 R000.0248;22328 R000.0294;22367 R000.0249;22957 R000.0\
    275;23023 R000.0250;22966 R000.0288;23032 R000.0251;23330 R000.0276;23381 R000.0252;23528 R000\
    .0299;23555 R000.0261;23691 R000.0281;23739 R000.0262;23698 R000.0291;23746 R000.0263;23915 R0\
    00.0282;23939 R000.0264;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 \
    R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04571 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-715455) 16777216, degreeTerms% "04571 1;04572 -\
    1;21651 -1;21717 -1;22229 -1;22284 -1;22237 -1;22292 -1;22812 -1;22854 -1;22329 -1;22368 -1;22\
    958 -1;23024 -1;22967 -1;23033 -1;23331 -1;23382 -1;23528 -1;23555 -1;23691 -1;23739 -1;23698 \
    -1;23746 -1;23915 -1;23939 -1;23778 -1;23812 -1;23958 -1;23991 -1;23966 -1;23999 -1;24041 -1;2\
    4086 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04572 P003.0967;21651 R000.0301;21717 R000.0253;22229 R000.0277;22284 R000.0254;22237 R000.028\
    9;22292 R000.0255;22812 R000.0278;22854 R000.0256;22329 R000.0295;22368 R000.0257;22958 R000.0\
    279;23024 R000.0258;22967 R000.0290;23033 R000.0259;23331 R000.0280;23382 R000.0260;23528 R000\
    .0299;23555 R000.0261;23691 R000.0281;23739 R000.0262;23698 R000.0291;23746 R000.0263;23915 R0\
    00.0282;23939 R000.0264;23778 R000.0296;23812 R000.0265;23958 R000.0283;23991 R000.0266;23966 \
    R000.0292;23999 R000.0267;24041 R000.0284;24086 R000.0268"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.More.x4Mask635At5
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-148991) 16777216, degreeTerms% "00547 1;00549 -\
    1;02106 -1;02813 -1;02870 -1;03295 -1;03217 -1;03553 -1;03566 -1;03670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00549 P001.0478;02106 P002.0780;02813 P002.0777;02870 P002.0770;03295 P002.0771;03217 P002.078\
    1;03553 P002.0779;03566 P002.0774;03670 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1697249) 67108864, degreeTerms% "00547 1;00565 \
    -1;01471 -1;02813 -1;01765 -1;03295 -1;02842 -1;03553 -1;03309 -1;03670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00565 P001.0478;01471 P002.0776;01765 P002.0769;02813 P002.0777;03295 P002.0771;02842 P002.077\
    8;03309 P002.0773;03553 P002.0779;03670 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1488455) 67108864, degreeTerms% "00547 1;00555 \
    -1;01508 -1;02870 -1;01765 -1;03295 -1;02884 -1;03566 -1;03309 -1;03670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00555 P001.0478;01508 P002.0768;01765 P002.0769;02870 P002.0770;03295 P002.0771;02884 P002.077\
    2;03309 P002.0773;03566 P002.0774;03670 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00547 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-379075) 16777216, degreeTerms% "00547 1;00548 -\
    1;02223 -1;03217 -1;02842 -1;03553 -1;02884 -1;03566 -1;03309 -1;03670 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00548 P001.0478;02223 P002.0814;02842 P002.0778;02884 P002.0772;03309 P002.0773;03217 P002.078\
    1;03553 P002.0779;03566 P002.0774;03670 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-932003) 33554432, degreeTerms% "02101 1;02106 -\
    1;04583 -1;06437 -1;06486 -1;08941 -1;06709 -1;09209 -1;09250 -1;12161 -1;12394 -1;12597 -1;12\
    618 -1;13398 -1;12928 -1;13714 -1;13761 -1;14266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02106 P003.0966;04583 P003.0967;06437 P003.0968;06486 P003.0969;08941 P003.0970;06709 P003.097\
    1;09209 P003.0972;09250 P003.0973;12161 P003.0974;12394 P003.0975;12597 P003.0976;12618 P003.1\
    002;13398 P003.0978;12928 P003.0979;13714 P003.0980;13761 P003.0981;14266 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1146175) 67108864, degreeTerms% "02101 1;0\
    2105 -1;05225 -1;06437 -1;07482 -1;08941 -1;08690 -1;09209 -1;12041 -1;12161 -1;09809 -1;1\
    2597 -1;10979 -1;13398 -1;13511 -1;13714 -1;13990 -1;14266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02105 P003.0966;05225 P003.0983;06437 P003.0968;07482 P003.0984;08941 P003.0970;08690 P003.098\
    5;09209 P003.0972;12041 P003.0986;12161 P003.0974;09809 P003.0987;12597 P003.0976;10979 P003.0\
    988;13398 P003.0978;13511 P003.0989;13714 P003.0980;13990 P003.0990;14266 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-194197) 67108864, degreeTerms% "02101 1;02104 \
    -1;05288 -1;06486 -1;07482 -1;08941 -1;08739 -1;09250 -1;12041 -1;12161 -1;09830 -1;12618 -1;1\
    0979 -1;13398 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02104 P003.0966;05288 P003.0991;06486 P003.0969;07482 P003.0984;08941 P003.0970;08739 P003.099\
    2;09250 P003.0973;12041 P003.0986;12161 P003.0974;09830 P003.0993;12618 P003.1002;10979 P003.0\
    988;13398 P003.0978;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1076967) 33554432, degreeTerms% "02101 1;0\
    2103 -1;05863 -1;06709 -1;08690 -1;09209 -1;08739 -1;09250 -1;12041 -1;12161 -1;12795 -1;1\
    2928 -1;13511 -1;13714 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02103 P003.0966;05863 P003.0995;06709 P003.0971;08690 P003.0985;09209 P003.0972;08739 P003.099\
    2;09250 P003.0973;12041 P003.0986;12161 P003.0974;12795 P003.0996;12928 P003.0979;13511 P003.0\
    989;13714 P003.0980;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02101 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-634391) 67108864, degreeTerms% "02101 1;02102 \
    -1;08605 -1;12394 -1;09809 -1;12597 -1;09830 -1;12618 -1;10979 -1;13398 -1;12795 -1;12928 -1;1\
    3511 -1;13714 -1;13558 -1;13761 -1;13990 -1;14266 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02102 P003.0966;08605 P003.0997;12394 P003.0975;09809 P003.0987;12597 P003.0976;09830 P003.099\
    3;12618 P003.1002;10979 P003.0988;13398 P003.0978;12795 P003.0996;12928 P003.0979;13511 P003.0\
    989;13714 P003.0980;13558 P003.0994;13761 P003.0981;13990 P003.0990;14266 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-166011) 67108864, degreeTerms% "04578 1;04583 \
    -1;16155 -1;16583 -1;16590 -1;17827 -1;16623 -1;17871 -1;17877 -1;21596 -1;21719 -2;22287 -2;2\
    2295 -2;22858 -2;22373 -2;23029 -2;23038 -2;23387 -2;23557 -1;23742 -1;23749 -1;23943 -1;2381\
    7 -1;23996 -1;24003 -1;24087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04583 P003.0967;16155 R000.0237;16583 R000.0238;16590 R000.0239;17827 R000.0240;16623 R000.024\
    1;17871 R000.0242;17877 R000.0243;21596 R000.0244;21719 R000.0245;22287 R000.0246;22295 R000.0\
    247;22858 R000.0248;22373 R000.0249;23029 R000.0250;23038 R000.0251;23387 R000.0252;21719 R000\
    .0253;22287 R000.0254;22295 R000.0255;22858 R000.0256;22373 R000.0257;23029 R000.0258;23038 R0\
    00.0259;23387 R000.0260;23557 R000.0261;23742 R000.0262;23749 R000.0263;23943 R000.0264;23817 \
    R000.0265;23996 R000.0266;24003 R000.0267;24087 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-130745) 67108864, degreeTerms% "04578 1;04582 \
    -1;16440 -1;16583 -1;17754 -1;17827 -1;17790 -1;17871 -1;21575 -1;21596 -1;22232 -2;22287 -2;2\
    2816 -2;22858 -2;22963 -2;23029 -2;23336 -2;23387 -2;23694 -1;23742 -1;23919 -1;23943 -1;2396\
    3 -1;23996 -1;24042 -1;24087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04582 P003.0967;16440 R000.0269;16583 R000.0238;17754 R000.0270;17827 R000.0240;17790 R000.027\
    1;17871 R000.0242;21575 R000.0272;21596 R000.0244;22232 R000.0273;22287 R000.0246;22816 R000.0\
    274;22858 R000.0248;22963 R000.0275;23029 R000.0250;23336 R000.0276;23387 R000.0252;22232 R000\
    .0277;22287 R000.0254;22816 R000.0278;22858 R000.0256;22963 R000.0279;23029 R000.0258;23336 R0\
    00.0280;23387 R000.0260;23694 R000.0281;23742 R000.0262;23919 R000.0282;23943 R000.0264;23963 \
    R000.0283;23996 R000.0266;24042 R000.0284;24087 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03536


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-391749) 67108864, degreeTerms% "04578 1;04581 -\
    1;16446 -1;16590 -1;17754 -1;17827 -1;17797 -1;17877 -1;21575 -1;21596 -1;22240 -2;22295 -2;22\
    816 -2;22858 -2;22972 -2;23038 -2;23336 -2;23387 -2;23701 -1;23749 -1;23919 -1;23943 -1;23970 \
    -1;24003 -1;24042 -1;24087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04581 P003.0967;16446 R000.0285;16590 R000.0239;17754 R000.0270;17827 R000.0240;17797 R000.028\
    6;17877 R000.0243;21575 R000.0272;21596 R000.0244;22240 R000.0287;22295 R000.0247;22816 R000.0\
    274;22858 R000.0248;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;22240 R000\
    .0289;22295 R000.0255;22816 R000.0278;22858 R000.0256;22972 R000.0290;23038 R000.0259;23336 R0\
    00.0280;23387 R000.0260;23701 R000.0291;23749 R000.0263;23919 R000.0282;23943 R000.0264;23970 \
    R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-85135) 67108864, degreeTerms% "04578 1;0458\
    0 -1;16472 -1;16623 -1;17790 -1;17871 -1;17797 -1;17877 -1;21575 -1;21596 -1;22334 -2;2237\
    3 -2;22963 -2;23029 -2;22972 -2;23038 -2;23336 -2;23387 -2;23783 -1;23817 -1;23963 -1;2399\
    6 -1;23970 -1;24003 -1;24042 -1;24087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04580 P003.0967;16472 R000.0293;16623 R000.0241;17790 R000.0271;17871 R000.0242;17797 R000.028\
    6;17877 R000.0243;21575 R000.0272;21596 R000.0244;22334 R000.0294;22373 R000.0249;22963 R000.0\
    275;23029 R000.0250;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;22334 R000\
    .0295;22373 R000.0257;22963 R000.0279;23029 R000.0258;22972 R000.0290;23038 R000.0259;23336 R0\
    00.0280;23387 R000.0260;23783 R000.0296;23817 R000.0265;23963 R000.0283;23996 R000.0266;23970 \
    R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04578 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-94195) 33554432, degreeTerms% "04578 1;0457\
    9 -1;21653 -1;21719 -1;22232 -1;22287 -1;22240 -1;22295 -1;22816 -1;22858 -1;22334 -1;2237\
    3 -1;22963 -1;23029 -1;22972 -1;23038 -1;23336 -1;23387 -1;23530 -1;23557 -1;23694 -1;2374\
    2 -1;23701 -1;23749 -1;23919 -1;23943 -1;23783 -1;23817 -1;23963 -1;23996 -1;23970 -1;2400\
    3 -1;24042 -1;24087 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04579 R000.0297;21653 R000.0298;21719 R000.0245;22232 R000.0273;22287 R000.0246;22240 R000.028\
    7;22295 R000.0247;22816 R000.0274;22858 R000.0248;22334 R000.0294;22373 R000.0249;22963 R000.0\
    275;23029 R000.0250;22972 R000.0288;23038 R000.0251;23336 R000.0276;23387 R000.0252;23530 R000\
    .0299;23557 R000.0261;23694 R000.0281;23742 R000.0262;23701 R000.0291;23749 R000.0263;23919 R0\
    00.0282;23943 R000.0264;23783 R000.0296;23817 R000.0265;23963 R000.0283;23996 R000.0266;23970 \
    R000.0292;24003 R000.0267;24042 R000.0284;24087 R000.0268"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-94195) 33554432, degreeTerms% "04578 1;0457\
    9 -1;21653 -1;21719 -1;22232 -1;22287 -1;22240 -1;22295 -1;22816 -1;22858 -1;22334 -1;2237\
    3 -1;22963 -1;23029 -1;22972 -1;23038 -1;23336 -1;23387 -1;23530 -1;23557 -1;23694 -1;2374\
    2 -1;23701 -1;23749 -1;23919 -1;23943 -1;23783 -1;23817 -1;23963 -1;23996 -1;23970 -1;2400\
    3 -1;24042 -1;24087 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-36317) 2097152, degreeTerms% "00612 1;00613 -1;\
    02127 -1;02833 -1;03043 -1;03381 -1;03161 -1;03542 -1;03618 -1;03720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00613 P001.0478;02127 P002.0814;02833 P002.0820;03043 P002.0772;03381 P002.0773;03161 P002.078\
    1;03542 P002.0813;03618 P002.0774;03720 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (78775) 33554432, degreeTerms% "00612 1;00625 -1;\
    01546 -1;02833 -1;01796 -1;03381 -1;02824 -1;03542 -1;03374 -1;03720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00625 P001.0478;01546 P002.0776;01796 P002.0769;02824 P002.0817;03374 P002.0771;02833 P002.082\
    0;03381 P002.0773;03542 P002.0813;03720 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2155673) 67108864, degreeTerms% "00612 1;00618 \
    -1;01683 -1;03043 -1;01796 -1;03381 -1;03036 -1;03618 -1;03374 -1;03720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00618 P001.0478;01683 P002.0768;01796 P002.0769;03036 P002.0770;03374 P002.0771;03043 P002.077\
    2;03381 P002.0773;03618 P002.0774;03720 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00612 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2232589) 67108864, degreeTerms% "00612 1;00615 \
    -1;02112 -1;03161 -1;02824 -1;03542 -1;03036 -1;03618 -1;03374 -1;03720 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00615 P001.0478;02112 P002.0780;02824 P002.0817;03036 P002.0770;03374 P002.0771;03161 P002.078\
    1;03542 P002.0813;03618 P002.0774;03720 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (100057) 33554432, degreeTerms% "02122 1;0212\
    7 -1;04589 -1;06444 -1;06507 -1;08955 -1;06688 -1;09202 -1;09264 -1;12167 -1;12400 -1;1266\
    1 -1;12709 -1;13430 -1;12914 -1;13707 -1;13768 -1;14273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02127 P003.0966;04589 P003.0967;06444 P003.0968;06507 P003.0969;08955 P003.0970;06688 P003.097\
    1;09202 P003.0972;09264 P003.0973;12167 P003.0974;12400 P003.0975;12661 P003.0976;12709 P003.0\
    977;13430 P003.0978;12914 P003.0979;13707 P003.0980;13768 P003.0981;14273 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-727115) 33554432, degreeTerms% "02122 1;02126 -\
    1;05232 -1;06444 -1;07507 -1;08955 -1;08683 -1;09202 -1;12048 -1;12167 -1;09872 -1;12661 -1;11\
    011 -1;13430 -1;13504 -1;13707 -1;13997 -1;14273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02126 P003.0966;05232 P003.0983;06444 P003.0968;07507 P003.0984;08955 P003.0970;08683 P003.098\
    5;09202 P003.0972;12048 P003.0986;12167 P003.0974;09872 P003.0987;12661 P003.0976;11011 P003.0\
    988;13430 P003.0978;13504 P003.0989;13707 P003.0980;13997 P003.0990;14273 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-150819) 8388608, degreeTerms% "02122 1;02125 -\
    1;05386 -1;06507 -1;07507 -1;08955 -1;08753 -1;09264 -1;12048 -1;12167 -1;09991 -1;12709 -1;11\
    011 -1;13430 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02125 P003.0966;05386 P003.0991;06507 P003.0969;07507 P003.0984;08955 P003.0970;08753 P003.099\
    2;09264 P003.0973;12048 P003.0986;12167 P003.0974;09991 P003.0993;12709 P003.0977;11011 P003.0\
    988;13430 P003.0978;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (77733) 33554432, degreeTerms% "02122 1;0212\
    4 -1;05845 -1;06688 -1;08683 -1;09202 -1;08753 -1;09264 -1;12048 -1;12167 -1;12784 -1;1291\
    4 -1;13504 -1;13707 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02124 P003.0966;05845 P003.1006;06688 P003.0971;08683 P003.0985;09202 P003.0972;08753 P003.099\
    2;09264 P003.0973;12048 P003.0986;12167 P003.0974;12784 P003.1003;12914 P003.0979;13504 P003.0\
    989;13707 P003.0980;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02122 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (23107) 8388608, degreeTerms% "02122 1;02123 -1;\
    08626 -1;12400 -1;09872 -1;12661 -1;09991 -1;12709 -1;11011 -1;13430 -1;12784 -1;12914 -1;1350\
    4 -1;13707 -1;13565 -1;13768 -1;13997 -1;14273 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02123 P003.0966;08626 P003.0997;12400 P003.0975;09872 P003.0987;12661 P003.0976;09991 P003.099\
    3;12709 P003.0977;11011 P003.0988;13430 P003.0978;12784 P003.1003;12914 P003.0979;13504 P003.0\
    989;13707 P003.0980;13565 P003.0994;13768 P003.0981;13997 P003.0990;14273 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (42271) 33554432, degreeTerms% "04584 1;0458\
    9 -1;16156 -1;16584 -1;16593 -1;17829 -1;16620 -1;17870 -1;17879 -1;21597 -1;21720 -2;2228\
    8 -2;22297 -2;22859 -2;22371 -2;23028 -2;23039 -2;23388 -2;23558 -1;23743 -1;23751 -1;2394\
    4 -1;23815 -1;23995 -1;24004 -1;24088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04589 P003.0967;16156 R000.0237;16584 R000.0238;16593 R000.0239;17829 R000.0240;16620 R000.024\
    1;17870 R000.0242;17879 R000.0243;21597 R000.0244;21720 R000.0245;22288 R000.0246;22297 R000.0\
    247;22859 R000.0248;22371 R000.0249;23028 R000.0250;23039 R000.0251;23388 R000.0252;21720 R000\
    .0253;22288 R000.0254;22297 R000.0255;22859 R000.0256;22371 R000.0257;23028 R000.0258;23039 R0\
    00.0259;23388 R000.0260;23558 R000.0261;23743 R000.0262;23751 R000.0263;23944 R000.0264;23815 \
    R000.0265;23995 R000.0266;24004 R000.0267;24088 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (658801) 33554432, degreeTerms% "04584 1;04588 -\
    1;16441 -1;16584 -1;17755 -1;17829 -1;17789 -1;17870 -1;21576 -1;21597 -1;22233 -2;22288 -2;22\
    817 -2;22859 -2;22962 -2;23028 -2;23337 -2;23388 -2;23695 -1;23743 -1;23920 -1;23944 -1;23962 \
    -1;23995 -1;24043 -1;24088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04588 P003.0967;16441 R000.0269;16584 R000.0238;17755 R000.0270;17829 R000.0240;17789 R000.027\
    1;17870 R000.0242;21576 R000.0272;21597 R000.0244;22233 R000.0273;22288 R000.0246;22817 R000.0\
    274;22859 R000.0248;22962 R000.0275;23028 R000.0250;23337 R000.0276;23388 R000.0252;22233 R000\
    .0277;22288 R000.0254;22817 R000.0278;22859 R000.0256;22962 R000.0279;23028 R000.0258;23337 R0\
    00.0280;23388 R000.0260;23695 R000.0281;23743 R000.0262;23920 R000.0282;23944 R000.0264;23962 \
    R000.0283;23995 R000.0266;24043 R000.0284;24088 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-815565) 67108864, degreeTerms% "04584 1;04587 \
    -1;16449 -1;16593 -1;17755 -1;17829 -1;17799 -1;17879 -1;21576 -1;21597 -1;22242 -2;22297 -2;2\
    2817 -2;22859 -2;22973 -2;23039 -2;23337 -2;23388 -2;23703 -1;23751 -1;23920 -1;23944 -1;2397\
    1 -1;24004 -1;24043 -1;24088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04587 P003.0967;16449 R000.0285;16593 R000.0239;17755 R000.0270;17829 R000.0240;17799 R000.028\
    6;17879 R000.0243;21576 R000.0272;21597 R000.0244;22242 R000.0287;22297 R000.0247;22817 R000.0\
    274;22859 R000.0248;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;22242 R000\
    .0289;22297 R000.0255;22817 R000.0278;22859 R000.0256;22973 R000.0290;23039 R000.0259;23337 R0\
    00.0280;23388 R000.0260;23703 R000.0291;23751 R000.0263;23920 R000.0282;23944 R000.0264;23971 \
    R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03552


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2044001) 67108864, degreeTerms% "04584 1;04586 \
    -1;16469 -1;16620 -1;17789 -1;17870 -1;17799 -1;17879 -1;21576 -1;21597 -1;22332 -2;22371 -2;2\
    2962 -2;23028 -2;22973 -2;23039 -2;23337 -2;23388 -2;23781 -1;23815 -1;23962 -1;23995 -1;2397\
    1 -1;24004 -1;24043 -1;24088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04586 P003.0967;16469 R000.0293;16620 R000.0241;17789 R000.0271;17870 R000.0242;17799 R000.028\
    6;17879 R000.0243;21576 R000.0272;21597 R000.0244;22332 R000.0294;22371 R000.0249;22962 R000.0\
    275;23028 R000.0250;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;22332 R000\
    .0295;22371 R000.0257;22962 R000.0279;23028 R000.0258;22973 R000.0290;23039 R000.0259;23337 R0\
    00.0280;23388 R000.0260;23781 R000.0296;23815 R000.0265;23962 R000.0283;23995 R000.0266;23971 \
    R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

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
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04584 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (111081) 16777216, degreeTerms% "04584 1;0458\
    5 -1;21654 -1;21720 -1;22233 -1;22288 -1;22242 -1;22297 -1;22817 -1;22859 -1;22332 -1;2237\
    1 -1;22962 -1;23028 -1;22973 -1;23039 -1;23337 -1;23388 -1;23531 -1;23558 -1;23695 -1;2374\
    3 -1;23703 -1;23751 -1;23920 -1;23944 -1;23781 -1;23815 -1;23962 -1;23995 -1;23971 -1;2400\
    4 -1;24043 -1;24088 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04585 R000.0297;21654 R000.0298;21720 R000.0245;22233 R000.0273;22288 R000.0246;22242 R000.028\
    7;22297 R000.0247;22817 R000.0274;22859 R000.0248;22332 R000.0294;22371 R000.0249;22962 R000.0\
    275;23028 R000.0250;22973 R000.0288;23039 R000.0251;23337 R000.0276;23388 R000.0252;23531 R000\
    .0299;23558 R000.0261;23695 R000.0281;23743 R000.0262;23703 R000.0291;23751 R000.0263;23920 R0\
    00.0282;23944 R000.0264;23781 R000.0296;23815 R000.0265;23962 R000.0283;23995 R000.0266;23971 \
    R000.0292;24004 R000.0267;24043 R000.0284;24088 R000.0268"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (111081) 16777216, degreeTerms% "04584 1;0458\
    5 -1;21654 -1;21720 -1;22233 -1;22288 -1;22242 -1;22297 -1;22817 -1;22859 -1;22332 -1;2237\
    1 -1;22962 -1;23028 -1;22973 -1;23039 -1;23337 -1;23388 -1;23531 -1;23558 -1;23695 -1;2374\
    3 -1;23703 -1;23751 -1;23920 -1;23944 -1;23781 -1;23815 -1;23962 -1;23995 -1;23971 -1;2400\
    4 -1;24043 -1;24088 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (498071) 67108864, degreeTerms% "00660 1;0066\
    1 -1;02148 -1;02917 -1;02972 -1;03431 -1;03174 -1;03596 -1;03591 -1;03748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00661 P001.0478;02148 P002.0833;02972 P002.0820;02917 P002.0829;03431 P002.0831;03174 P002.078\
    1;03591 P002.0813;03596 P002.0832;03748 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (447951) 16777216, degreeTerms% "00660 1;0066\
    6 -1;01608 -1;02917 -1;01824 -1;03431 -1;02963 -1;03596 -1;03424 -1;03748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00666 P001.0478;01608 P002.0830;01824 P002.0769;02963 P002.0821;03424 P002.0771;02917 P002.082\
    9;03431 P002.0831;03596 P002.0832;03748 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2347303) 67108864, degreeTerms% "00660 1;00669 -\
    1;01604 -1;02972 -1;01824 -1;03431 -1;02908 -1;03591 -1;03424 -1;03748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00669 P003.1004;01604 P002.0776;01824 P002.0769;02908 P002.0817;03424 P002.0771;02972 P002.082\
    0;03431 P002.0831;03591 P002.0813;03748 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00660 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1071279) 33554432, degreeTerms% "00660 1;00663 \
    -1;02133 -1;03174 -1;02963 -1;03596 -1;02908 -1;03591 -1;03424 -1;03748 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00663 P001.0478;02133 P002.0780;02908 P002.0817;02963 P002.0821;03424 P002.0771;03174 P002.078\
    1;03591 P002.0813;03596 P002.0832;03748 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (853431) 67108864, degreeTerms% "02143 1;0214\
    8 -1;04595 -1;06458 -1;06493 -1;08969 -1;06695 -1;09216 -1;09243 -1;12180 -1;12406 -1;1266\
    8 -1;12702 -1;13440 -1;12921 -1;13721 -1;13754 -1;14280 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02148 P003.0966;04595 P003.0967;06458 P003.0968;06493 P003.0969;08969 P003.0970;06695 P003.097\
    1;09216 P003.0972;09243 P003.0973;12180 P003.0974;12406 P003.0975;12668 P003.0976;12702 P003.0\
    977;13440 P003.0978;12921 P003.0979;13721 P003.0980;13754 P003.0981;14280 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2658535) 33554432, degreeTerms% "02143 1;02147 \
    -1;05260 -1;06458 -1;07519 -1;08969 -1;08704 -1;09216 -1;12055 -1;12180 -1;09886 -1;12668 -1;1\
    1029 -1;13440 -1;13518 -1;13721 -1;14004 -1;14280 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02147 P003.0966;05260 P003.0983;06458 P003.0968;07519 P003.0984;08969 P003.0970;08704 P003.098\
    5;09216 P003.0972;12055 P003.0986;12180 P003.0974;09886 P003.0987;12668 P003.0976;11029 P003.0\
    988;13440 P003.0978;13518 P003.0989;13721 P003.0980;14004 P003.0990;14280 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-95793) 33554432, degreeTerms% "02143 1;0214\
    6 -1;05323 -1;06493 -1;07519 -1;08969 -1;08732 -1;09243 -1;12055 -1;12180 -1;09956 -1;1270\
    2 -1;11029 -1;13440 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02146 P003.0966;05323 P003.0991;06493 P003.0969;07519 P003.0984;08969 P003.0970;08732 P003.099\
    2;09243 P003.0973;12055 P003.0986;12180 P003.0974;09956 P003.0993;12702 P003.0977;11029 P003.0\
    988;13440 P003.0978;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1253479) 16777216, degreeTerms% "02143 1;0\
    2145 -1;05849 -1;06695 -1;08704 -1;09216 -1;08732 -1;09243 -1;12055 -1;12180 -1;12788 -1;1\
    2921 -1;13518 -1;13721 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02145 P003.0966;05849 R000.0302;06695 P003.0971;08704 P003.0985;09216 P003.0972;08732 P003.099\
    2;09243 P003.0973;12055 P003.0986;12180 P003.0974;12788 P003.1005;12921 P003.0979;13518 P003.0\
    989;13721 P003.0980;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02143 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4924977) 67108864, degreeTerms% "02143 1;0\
    2144 -1;08639 -1;12406 -1;09886 -1;12668 -1;09956 -1;12702 -1;11029 -1;13440 -1;12788 -1;1\
    2921 -1;13518 -1;13721 -1;13551 -1;13754 -1;14004 -1;14280 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02144 P003.0966;08639 P003.0997;12406 P003.0975;09886 P003.0987;12668 P003.0976;09956 P003.099\
    3;12702 P003.0977;11029 P003.0988;13440 P003.0978;12788 P003.1005;12921 P003.0979;13518 P003.0\
    989;13721 P003.0980;13551 P003.0994;13754 P003.0981;14004 P003.0990;14280 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1165771) 33554432, degreeTerms% "04590 1;0\
    4595 -1;16157 -1;16586 -1;16591 -1;17831 -1;16621 -1;17872 -1;17876 -1;21599 -1;21721 -2;2\
    2289 -2;22296 -2;22860 -2;22372 -2;23030 -2;23037 -2;23389 -2;23559 -1;23744 -1;23750 -1;2\
    3945 -1;23816 -1;23997 -1;24002 -1;24089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04595 P003.0967;16157 R000.0237;16586 R000.0238;16591 R000.0239;17831 R000.0240;16621 R000.024\
    1;17872 R000.0242;17876 R000.0243;21599 R000.0244;21721 R000.0245;22289 R000.0246;22296 R000.0\
    247;22860 R000.0248;22372 R000.0249;23030 R000.0250;23037 R000.0251;23389 R000.0252;21721 R000\
    .0253;22289 R000.0254;22296 R000.0255;22860 R000.0256;22372 R000.0257;23030 R000.0258;23037 R0\
    00.0259;23389 R000.0260;23559 R000.0261;23744 R000.0262;23750 R000.0263;23945 R000.0264;23816 \
    R000.0265;23997 R000.0266;24002 R000.0267;24089 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (673177) 16777216, degreeTerms% "04590 1;04594 -\
    1;16443 -1;16586 -1;17756 -1;17831 -1;17792 -1;17872 -1;21577 -1;21599 -1;22234 -2;22289 -2;22\
    818 -2;22860 -2;22964 -2;23030 -2;23338 -2;23389 -2;23696 -1;23744 -1;23921 -1;23945 -1;23964 \
    -1;23997 -1;24044 -1;24089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04594 P003.0967;16443 R000.0269;16586 R000.0238;17756 R000.0270;17831 R000.0240;17792 R000.027\
    1;17872 R000.0242;21577 R000.0272;21599 R000.0244;22234 R000.0273;22289 R000.0246;22818 R000.0\
    274;22860 R000.0248;22964 R000.0275;23030 R000.0250;23338 R000.0276;23389 R000.0252;22234 R000\
    .0277;22289 R000.0254;22818 R000.0278;22860 R000.0256;22964 R000.0279;23030 R000.0258;23338 R0\
    00.0280;23389 R000.0260;23696 R000.0281;23744 R000.0262;23921 R000.0282;23945 R000.0264;23964 \
    R000.0283;23997 R000.0266;24044 R000.0284;24089 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (131517) 33554432, degreeTerms% "04590 1;04593 -\
    1;16447 -1;16591 -1;17756 -1;17831 -1;17796 -1;17876 -1;21577 -1;21599 -1;22241 -2;22296 -2;22\
    818 -2;22860 -2;22971 -2;23037 -2;23338 -2;23389 -2;23702 -1;23750 -1;23921 -1;23945 -1;23969 \
    -1;24002 -1;24044 -1;24089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04593 P003.0967;16447 R000.0285;16591 R000.0239;17756 R000.0270;17831 R000.0240;17796 R000.028\
    6;17876 R000.0243;21577 R000.0272;21599 R000.0244;22241 R000.0287;22296 R000.0247;22818 R000.0\
    274;22860 R000.0248;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;22241 R000\
    .0289;22296 R000.0255;22818 R000.0278;22860 R000.0256;22971 R000.0290;23037 R000.0259;23338 R0\
    00.0280;23389 R000.0260;23702 R000.0291;23750 R000.0263;23921 R000.0282;23945 R000.0264;23969 \
    R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.More.x4Mask635At2
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1259621) 33554432, degreeTerms% "04590 1;0\
    4592 -1;16470 -1;16621 -1;17792 -1;17872 -1;17796 -1;17876 -1;21577 -1;21599 -1;22333 -2;2\
    2372 -2;22964 -2;23030 -2;22971 -2;23037 -2;23338 -2;23389 -2;23782 -1;23816 -1;23964 -1;2\
    3997 -1;23969 -1;24002 -1;24044 -1;24089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04592 P003.0967;16470 R000.0293;16621 R000.0241;17792 R000.0271;17872 R000.0242;17796 R000.028\
    6;17876 R000.0243;21577 R000.0272;21599 R000.0244;22333 R000.0294;22372 R000.0249;22964 R000.0\
    275;23030 R000.0250;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;22333 R000\
    .0295;22372 R000.0257;22964 R000.0279;23030 R000.0258;22971 R000.0290;23037 R000.0259;23338 R0\
    00.0280;23389 R000.0260;23782 R000.0296;23816 R000.0265;23964 R000.0283;23997 R000.0266;23969 \
    R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03568


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04590 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-306485) 67108864, degreeTerms% "04590 1;04591 -\
    1;21655 -1;21721 -1;22234 -1;22289 -1;22241 -1;22296 -1;22818 -1;22860 -1;22333 -1;22372 -1;22\
    964 -1;23030 -1;22971 -1;23037 -1;23338 -1;23389 -1;23532 -1;23559 -1;23696 -1;23744 -1;23702 \
    -1;23750 -1;23921 -1;23945 -1;23782 -1;23816 -1;23964 -1;23997 -1;23969 -1;24002 -1;24044 -1;2\
    4089 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04591 R000.0297;21655 R000.0298;21721 R000.0245;22234 R000.0273;22289 R000.0246;22241 R000.028\
    7;22296 R000.0247;22818 R000.0274;22860 R000.0248;22333 R000.0294;22372 R000.0249;22964 R000.0\
    275;23030 R000.0250;22971 R000.0288;23037 R000.0251;23338 R000.0276;23389 R000.0252;23532 R000\
    .0299;23559 R000.0261;23696 R000.0281;23744 R000.0262;23702 R000.0291;23750 R000.0263;23921 R0\
    00.0282;23945 R000.0264;23782 R000.0296;23816 R000.0265;23964 R000.0283;23997 R000.0266;23969 \
    R000.0292;24002 R000.0267;24044 R000.0284;24089 R000.0268"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-306485) 67108864, degreeTerms% "04590 1;04591 -\
    1;21655 -1;21721 -1;22234 -1;22289 -1;22241 -1;22296 -1;22818 -1;22860 -1;22333 -1;22372 -1;22\
    964 -1;23030 -1;22971 -1;23037 -1;23338 -1;23389 -1;23532 -1;23559 -1;23696 -1;23744 -1;23702 \
    -1;23750 -1;23921 -1;23945 -1;23782 -1;23816 -1;23964 -1;23997 -1;23969 -1;24002 -1;24044 -1;2\
    4089 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (218907) 33554432, degreeTerms% "02160 1;0216\
    4 -1;04601 -1;06556 -2;09007 -1;06746 -1;09277 -2;12185 -1;12340 -1;12716 -2;13448 -1;1293\
    4 -1;13775 -2;14286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02164 P003.0966;04601 P003.0967;06556 P003.0968;06556 P003.0969;09007 P003.0970;06746 P003.097\
    1;09277 P003.0972;09277 P003.0973;12185 P003.0974;12340 P003.0975;12716 P003.0999;12716 P003.0\
    977;13448 P003.1000;12934 P003.0979;13775 P003.0980;13775 P003.0981;14286 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (473505) 33554432, degreeTerms% "02160 1;0216\
    3 -1;05393 -1;06556 -1;07562 -1;09007 -1;08767 -1;09277 -1;12066 -1;12185 -1;10033 -1;1271\
    6 -1;11068 -1;13448 -1;13572 -1;13775 -1;14010 -1;14286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02163 P003.1001;05393 P003.0983;06556 P003.0968;07562 P003.0984;09007 P003.0970;08767 P003.098\
    5;09277 P003.0972;12066 P003.0986;12185 P003.0974;10033 P003.0987;12716 P003.0999;11068 P003.0\
    988;13448 P003.1000;13572 P003.0989;13775 P003.0980;14010 P003.0990;14286 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (473505) 33554432, degreeTerms% "02160 1;0216\
    3 -1;05393 -1;06556 -1;07562 -1;09007 -1;08767 -1;09277 -1;12066 -1;12185 -1;10033 -1;1271\
    6 -1;11068 -1;13448 -1;13572 -1;13775 -1;14010 -1;14286 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2558737) 67108864, degreeTerms% "02160 1;02162 \
    -1;05869 -1;06746 -1;08767 -2;09277 -2;12066 -1;12185 -1;12801 -1;12934 -1;13572 -2;13775 -2;1\
    4010 -1;14286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02162 P003.0966;05869 P003.0995;06746 P003.0971;08767 P003.0985;09277 P003.0972;08767 P003.099\
    2;09277 P003.0973;12066 P003.0986;12185 P003.0974;12801 P003.0996;12934 P003.0979;13572 P003.0\
    989;13775 P003.0980;13572 P003.0994;13775 P003.0981;14010 P003.0990;14286 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02160 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (101215) 67108864, degreeTerms% "02160 1;0216\
    1 -1;08541 -1;12340 -1;10033 -2;12716 -2;11068 -1;13448 -1;12801 -1;12934 -1;13572 -2;1377\
    5 -2;14010 -1;14286 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02161 P003.0966;08541 P003.0997;12340 P003.0975;10033 P003.0987;12716 P003.0999;10033 P003.099\
    3;12716 P003.0977;11068 P003.0988;13448 P003.1000;12801 P003.0996;12934 P003.0979;13572 P003.0\
    989;13775 P003.0980;13572 P003.0994;13775 P003.0981;14010 P003.0990;14286 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (244573) 67108864, degreeTerms% "04596 1;0460\
    1 -1;16158 -1;16600 -2;17837 -1;16629 -1;17881 -2;21600 -1;21708 -1;22298 -2;22861 -1;2237\
    4 -1;23040 -2;23390 -1;21722 -1;22305 -2;22867 -1;22380 -1;23048 -2;23397 -1;23560 -1;2375\
    2 -2;23946 -1;23818 -1;24005 -2;24090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04601 P003.0967;16158 R000.0237;16600 R000.0238;16600 R000.0239;17837 R000.0240;16629 R000.024\
    1;17881 R000.0242;17881 R000.0243;21600 R000.0244;21708 R000.0245;22298 R000.0246;22298 R000.0\
    247;22861 R000.0248;22374 R000.0249;23040 R000.0250;23040 R000.0251;23390 R000.0252;21722 R000\
    .0253;22305 R000.0254;22305 R000.0255;22867 R000.0256;22380 R000.0257;23048 R000.0258;23048 R0\
    00.0259;23397 R000.0260;23560 R000.0261;23752 R000.0262;23752 R000.0263;23946 R000.0264;23818 \
    R000.0265;24005 R000.0266;24005 R000.0267;24090 R000.0268"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-51659) 16777216, degreeTerms% "04596 1;0460\
    0 -1;16450 -1;16600 -1;17757 -1;17837 -1;17801 -1;17881 -1;21579 -1;21600 -1;22243 -1;2229\
    8 -1;22819 -1;22861 -1;22974 -1;23040 -1;23339 -1;23390 -1;22250 -1;22305 -1;22825 -1;2286\
    7 -1;22982 -1;23048 -1;23346 -1;23397 -1;23704 -1;23752 -1;23922 -1;23946 -1;23972 -1;2400\
    5 -1;24045 -1;24090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04600 R000.0300;16450 R000.0269;16600 R000.0238;17757 R000.0270;17837 R000.0240;17801 R000.027\
    1;17881 R000.0242;21579 R000.0272;21600 R000.0244;22243 R000.0273;22298 R000.0246;22819 R000.0\
    274;22861 R000.0248;22974 R000.0275;23040 R000.0250;23339 R000.0276;23390 R000.0252;22250 R000\
    .0277;22305 R000.0254;22825 R000.0278;22867 R000.0256;22982 R000.0279;23048 R000.0258;23346 R0\
    00.0280;23397 R000.0260;23704 R000.0281;23752 R000.0262;23922 R000.0282;23946 R000.0264;23972 \
    R000.0283;24005 R000.0266;24045 R000.0284;24090 R000.0268"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-51659) 16777216, degreeTerms% "04596 1;0460\
    0 -1;16450 -1;16600 -1;17757 -1;17837 -1;17801 -1;17881 -1;21579 -1;21600 -1;22243 -1;2229\
    8 -1;22819 -1;22861 -1;22974 -1;23040 -1;23339 -1;23390 -1;22250 -1;22305 -1;22825 -1;2286\
    7 -1;22982 -1;23048 -1;23346 -1;23397 -1;23704 -1;23752 -1;23922 -1;23946 -1;23972 -1;2400\
    5 -1;24045 -1;24090 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2010789) 33554432, degreeTerms% "04596 1;0\
    4599 -1;16473 -1;16629 -1;17801 -2;17881 -2;21579 -1;21600 -1;22335 -1;22374 -1;22974 -2;2\
    3040 -2;23339 -1;23390 -1;22341 -1;22380 -1;22982 -2;23048 -2;23346 -1;23397 -1;23784 -1;2\
    3818 -1;23972 -2;24005 -2;24045 -1;24090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04599 P003.0967;16473 R000.0293;16629 R000.0241;17801 R000.0271;17881 R000.0242;17801 R000.028\
    6;17881 R000.0243;21579 R000.0272;21600 R000.0244;22335 R000.0294;22374 R000.0249;22974 R000.0\
    275;23040 R000.0250;22974 R000.0288;23040 R000.0251;23339 R000.0276;23390 R000.0252;22341 R000\
    .0295;22380 R000.0257;22982 R000.0279;23048 R000.0258;22982 R000.0290;23048 R000.0259;23346 R0\
    00.0280;23397 R000.0260;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 \
    R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.More.x4Mask635At3
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-49123) 4194304, degreeTerms% "04596 1;0459\
    8 -1;21643 -1;21708 -1;22243 -2;22298 -2;22819 -1;22861 -1;22335 -1;22374 -1;22974 -2;2304\
    0 -2;23339 -1;23390 -1;23533 -1;23560 -1;23704 -2;23752 -2;23922 -1;23946 -1;23784 -1;2381\
    8 -1;23972 -2;24005 -2;24045 -1;24090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04598 P003.0967;21643 R000.0298;21708 R000.0245;22243 R000.0273;22298 R000.0246;22243 R000.028\
    7;22298 R000.0247;22819 R000.0274;22861 R000.0248;22335 R000.0294;22374 R000.0249;22974 R000.0\
    275;23040 R000.0250;22974 R000.0288;23040 R000.0251;23339 R000.0276;23390 R000.0252;23533 R000\
    .0299;23560 R000.0261;23704 R000.0281;23752 R000.0262;23704 R000.0291;23752 R000.0263;23922 R0\
    00.0282;23946 R000.0264;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 \
    R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.More.x4Mask635At4
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04596 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (753259) 33554432, degreeTerms% "04596 1;04597 -\
    1;21656 -1;21722 -1;22250 -2;22305 -2;22825 -1;22867 -1;22341 -1;22380 -1;22982 -2;23048 -2;23\
    346 -1;23397 -1;23533 -1;23560 -1;23704 -2;23752 -2;23922 -1;23946 -1;23784 -1;23818 -1;23972 \
    -2;24005 -2;24045 -1;24090 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04597 P003.0967;21656 R000.0301;21722 R000.0253;22250 R000.0277;22305 R000.0254;22250 R000.028\
    9;22305 R000.0255;22825 R000.0278;22867 R000.0256;22341 R000.0295;22380 R000.0257;22982 R000.0\
    279;23048 R000.0258;22982 R000.0290;23048 R000.0259;23346 R000.0280;23397 R000.0260;23533 R000\
    .0299;23560 R000.0261;23704 R000.0281;23752 R000.0262;23704 R000.0291;23752 R000.0263;23922 R0\
    00.0282;23946 R000.0264;23784 R000.0296;23818 R000.0265;23972 R000.0283;24005 R000.0266;23972 \
    R000.0292;24005 R000.0267;24045 R000.0284;24090 R000.0268"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.DegreeTransfer.More.x4Mask635At5
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-471933) 16777216, degreeTerms% "04602 1;04606 \
    -1;16159 -1;16601 -2;17838 -1;16630 -1;17882 -2;21601 -1;21711 -2;22299 -4;22862 -2;22375 -2;2\
    3041 -4;23391 -2;23561 -1;23753 -2;23947 -1;23819 -1;24006 -2;24091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04606 P003.0967;16159 R000.0237;16601 R000.0238;16601 R000.0239;17838 R000.0240;16630 R000.024\
    1;17882 R000.0242;17882 R000.0243;21601 R000.0244;21711 R000.0245;22299 R000.0246;22299 R000.0\
    247;22862 R000.0248;22375 R000.0249;23041 R000.0250;23041 R000.0251;23391 R000.0252;21711 R000\
    .0253;22299 R000.0254;22299 R000.0255;22862 R000.0256;22375 R000.0257;23041 R000.0258;23041 R0\
    00.0259;23391 R000.0260;23561 R000.0261;23753 R000.0262;23753 R000.0263;23947 R000.0264;23819 \
    R000.0265;24006 R000.0266;24006 R000.0267;24091 R000.0268"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4Mask635At0
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨635, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04602 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (918949) 67108864, degreeTerms% "04602 1;04605 -\
    1;16451 -1;16601 -1;17758 -1;17838 -1;17802 -1;17882 -1;21580 -1;21601 -1;22244 -2;22299 -2;22\
    820 -2;22862 -2;22975 -2;23041 -2;23340 -2;23391 -2;23705 -1;23753 -1;23923 -1;23947 -1;23973 \
    -1;24006 -1;24046 -1;24091 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04605 R000.0300;16451 R000.0269;16601 R000.0238;17758 R000.0270;17838 R000.0240;17802 R000.027\
    1;17882 R000.0242;21580 R000.0272;21601 R000.0244;22244 R000.0273;22299 R000.0246;22820 R000.0\
    274;22862 R000.0248;22975 R000.0275;23041 R000.0250;23340 R000.0276;23391 R000.0252;22244 R000\
    .0277;22299 R000.0254;22820 R000.0278;22862 R000.0256;22975 R000.0279;23041 R000.0258;23340 R0\
    00.0280;23391 R000.0260;23705 R000.0281;23753 R000.0262;23923 R000.0282;23947 R000.0264;23973 \
    R000.0283;24006 R000.0266;24046 R000.0284;24091 R000.0268"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4Mask635At1
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (918949) 67108864, degreeTerms% "04602 1;04605 -\
    1;16451 -1;16601 -1;17758 -1;17838 -1;17802 -1;17882 -1;21580 -1;21601 -1;22244 -2;22299 -2;22\
    820 -2;22862 -2;22975 -2;23041 -2;23340 -2;23391 -2;23705 -1;23753 -1;23923 -1;23947 -1;23973 \
    -1;24006 -1;24046 -1;24091 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03568
end
end
