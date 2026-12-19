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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00511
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
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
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
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.P003
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R003
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Replay.Keys.P001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010


public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.DegreeTransfer.R000

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

/- ENReplay.Batches.Degree.B0080 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05120


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-19547125) 67108864, degreeTerms% "00426 1;0043\
    2 -1;01223 -1;01642 -1;02171 -1;02378 -1;02676 -1;02980 -1;03249 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00432 P001.0481;01223 P001.0531;01642 P001.0524;02171 P001.0532;02378 P001.0526;02676 P001.057\
    3;02980 P001.0528;03249 P001.0534;03495 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00426 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (2338553) 33554432, degreeTerms% "00426 1;00427 -\
    1;01888 -1;02480 -1;02685 -1;02989 -1;02676 -1;02980 -1;03249 -1;03495 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00427 P001.0481;01888 P001.0537;02480 P001.0577;02676 P001.0573;02980 P001.0528;02685 P001.053\
    6;02989 P001.0570;03249 P001.0534;03495 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2017121) 67108864, degreeTerms% "01218 1;01228 \
    -1;04039 -1;05634 -1;04302 -1;06574 -1;05348 -1;08426 -1;05935 -1;09016 -1;06119 -1;09688 -1;0\
    6530 -1;10267 -1;08741 -1;10693 -1;08996 -1;10911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01228 P002.0680;04039 P002.0681;04302 P002.0653;05348 P002.0669;05935 P002.0655;06119 P002.067\
    7;06530 P002.0657;08741 P002.0671;08996 P002.0659;05634 P002.0682;06574 P002.0661;08426 P002.0\
    673;09016 P002.0663;09688 P002.0679;10267 P002.0693;10693 P002.0675;10911 P002.0667"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-148115) 33554432, degreeTerms% "01218 1;01219 -\
    1;05169 -1;05634 -1;06153 -1;06574 -1;08281 -1;08426 -1;08777 -1;09016 -1;09556 -1;09688 -1;09\
    693 -1;10267 -1;10393 -1;10693 -1;10678 -1;10911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01219 P002.0680;05169 P002.0683;06153 R002.0853;05634 P002.0682;06574 P002.0661;08281 P002.067\
    2;08777 P002.0662;08426 P002.0673;09016 P002.0663;09556 P002.0694;09693 P002.0686;09688 P002.0\
    679;10267 P002.0693;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1945529) 67108864, degreeTerms% "01218 1;01233 \
    -1;04018 -1;04302 -1;06153 -1;06574 -1;05291 -1;05935 -1;08777 -1;09016 -1;05596 -1;06530 -1;0\
    9693 -1;10267 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01233 P002.0680;04018 P005.1672;04302 P002.0653;05291 P002.0654;05935 P002.0655;05596 P002.065\
    6;06530 P002.0657;08412 P002.0658;08996 P002.0659;06153 R002.0853;06574 P002.0661;08777 P002.0\
    662;09016 P002.0663;09693 P002.0686;10267 P002.0693;10678 P002.0666;10911 P002.0667"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1035719) 33554432, degreeTerms% "01218 1;01224 -\
    1;04922 -1;05348 -1;08281 -1;08426 -1;05291 -1;05935 -1;08777 -1;09016 -1;08261 -1;08741 -1;10\
    393 -1;10693 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01224 P002.0680;04922 P002.0688;05291 P002.0654;05348 P002.0669;05935 P002.0655;08261 P002.068\
    9;08412 P002.0658;08741 P002.0671;08996 P002.0659;08281 P002.0672;08777 P002.0662;08426 P002.0\
    673;09016 P002.0663;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01218 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1754443) 67108864, degreeTerms% "01218 1;01221 \
    -1;05123 -1;06119 -1;09556 -1;09688 -1;05596 -1;06530 -1;09693 -1;10267 -1;08261 -1;08741 -1;1\
    0393 -1;10693 -1;08412 -1;08996 -1;10678 -1;10911 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01221 P002.0680;05123 P002.0676;05596 P002.0656;06119 P002.0677;06530 P002.0657;08261 P002.068\
    9;08412 P002.0658;08741 P002.0671;08996 P002.0659;09556 P002.0694;09693 P002.0686;09688 P002.0\
    679;10267 P002.0693;10393 P002.0674;10678 P002.0666;10693 P002.0675;10911 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-3060325) 67108864, degreeTerms% "05164 1;05\
    170 -1;16297 -1;16958 -1;17047 -1;18541 -1;18143 -1;18876 -1;21976 -1;22598 -1;18239 -1;22\
    207 -1;19080 -1;22784 -1;25683 -1;25898 -1;26046 -1;26810 -1;24167 -1;24233 -1;24732 -1;26\
    453 -1;26535 -1;26645 -1;28128 -1;28249 -1;27431 -1;28306 -1;27740 -1;28426 -1;28526 -1;28\
    647 -1;28768 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05170 R002.0854;16297 R002.0855;16958 R002.0856;17047 R002.0857;18541 R002.0858;18143 R002.085\
    9;18876 R002.0860;21976 R002.0861;22598 R002.0862;18239 R002.0863;22207 R002.0864;19080 R002.0\
    865;22784 R002.0866;25683 R002.0867;25898 R002.0868;26046 R002.0869;26810 R002.0870;24167 R002\
    .0871;24233 R002.0872;24732 R002.0873;26453 R002.0874;26535 R002.0875;26645 R002.0876;28128 R0\
    02.0877;28249 R002.0878;27431 R002.0879;28306 R002.0880;27740 R002.0881;28426 R002.0882;28526 \
    R002.0883;28647 R002.0884;28768 R002.0885;28912 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3134003) 67108864, degreeTerms% "05164 1;05\
    169 -1;16435 -1;16958 -1;18403 -1;18541 -1;18462 -1;18876 -1;22541 -1;22598 -1;22065 -1;22\
    207 -1;22693 -1;22784 -1;25851 -1;25898 -1;26744 -1;26810 -1;22170 -1;24233 -1;25771 -1;26\
    453 -1;26094 -1;26645 -1;28183 -1;28249 -1;28275 -1;28306 -1;28360 -1;28426 -1;28581 -1;28\
    647 -1;28834 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05169 R002.0854;16435 R002.0887;16958 R002.0856;18403 R002.0888;18541 R002.0858;18462 R002.088\
    9;18876 R002.0860;22541 R002.0890;22598 R002.0862;22065 R002.0891;22207 R002.0864;22693 R002.0\
    892;22784 R002.0866;25851 R002.0920;25898 R002.0868;26744 R002.0894;26810 R002.0870;22170 R002\
    .0895;24233 R002.0872;25771 R002.0896;26453 R002.0874;26094 R002.0897;26645 R002.0876;28183 R0\
    02.0898;28249 R002.0878;28275 R002.0899;28306 R002.0880;28360 R002.0900;28426 R002.0882;28581 \
    R002.0901;28647 R002.0884;28834 R002.0902;28912 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1955745) 67108864, degreeTerms% "05164 1;05\
    168 -1;16710 -1;17047 -1;18403 -1;18541 -1;21840 -1;21976 -1;22541 -1;22598 -1;18951 -1;19\
    080 -1;22693 -1;22784 -1;26002 -1;26046 -1;26744 -1;26810 -1;24502 -1;24732 -1;25771 -1;26\
    453 -1;28094 -1;28128 -1;28183 -1;28249 -1;27490 -1;27740 -1;28360 -1;28426 -1;28702 -1;28\
    768 -1;28834 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05168 R002.0854;16710 R002.0903;17047 R002.0857;18403 R002.0888;18541 R002.0858;21840 R002.090\
    4;21976 R002.0861;22541 R002.0890;22598 R002.0862;18951 R002.0905;19080 R002.0865;22693 R002.0\
    892;22784 R002.0866;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;24502 R002\
    .0907;24732 R002.0873;25771 R002.0896;26453 R002.0874;28094 R002.0908;28128 R002.0877;28183 R0\
    02.0898;28249 R002.0878;27490 R002.0909;27740 R002.0881;28360 R002.0900;28426 R002.0882;28702 \
    R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (2163745) 33554432, degreeTerms% "05164 1;05\
    167 -1;17932 -1;18143 -1;18462 -1;18876 -1;21840 -1;21976 -1;22541 -1;22598 -1;25630 -1;25\
    683 -1;25851 -1;25898 -1;26002 -1;26046 -1;26744 -1;26810 -1;25976 -1;26535 -1;26094 -1;26\
    645 -1;28094 -1;28128 -1;28183 -1;28249 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;28\
    768 -1;28834 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05167 R002.0854;17932 R002.0930;18143 R002.0859;18462 R002.0889;18876 R002.0860;21840 R002.090\
    4;21976 R002.0861;22541 R002.0890;22598 R002.0862;25630 R002.0912;25683 R002.0867;25851 R002.0\
    920;25898 R002.0868;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;25976 R002\
    .0913;26535 R002.0875;26094 R002.0897;26645 R002.0876;28094 R002.0908;28128 R002.0877;28183 R0\
    02.0898;28249 R002.0878;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 \
    R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1558899) 33554432, degreeTerms% "05164 1;0\
    5166 -1;18008 -1;18239 -1;22065 -1;22207 -1;18951 -1;19080 -1;22693 -1;22784 -1;25630 -1;2\
    5683 -1;25851 -1;25898 -1;26002 -1;26046 -1;26744 -1;26810 -1;27406 -1;27431 -1;28275 -1;2\
    8306 -1;27490 -1;27740 -1;28360 -1;28426 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;2\
    8768 -1;28834 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05166 R002.0854;18008 R002.0915;18239 R002.0863;22065 R002.0891;22207 R002.0864;18951 R002.090\
    5;19080 R002.0865;22693 R002.0892;22784 R002.0866;25630 R002.0912;25683 R002.0867;25851 R002.0\
    920;25898 R002.0868;26002 R002.0906;26046 R002.0869;26744 R002.0894;26810 R002.0870;27406 R002\
    .0916;27431 R002.0879;28275 R002.0899;28306 R002.0880;27490 R002.0909;27740 R002.0881;28360 R0\
    02.0900;28426 R002.0882;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 \
    R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05164 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-814211) 16777216, degreeTerms% "05164 1;05\
    165 -1;21790 -1;24167 -1;22170 -1;24233 -1;24502 -1;24732 -1;25771 -1;26453 -1;25976 -1;26\
    535 -1;26094 -1;26645 -1;28094 -1;28128 -1;28183 -1;28249 -1;27406 -1;27431 -1;28275 -1;28\
    306 -1;27490 -1;27740 -1;28360 -1;28426 -1;28471 -1;28526 -1;28581 -1;28647 -1;28702 -1;28\
    768 -1;28834 -1;28912 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05165 R002.0854;21790 R002.0921;24167 R002.0871;22170 R002.0895;24233 R002.0872;24502 R002.090\
    7;24732 R002.0873;25771 R002.0896;26453 R002.0874;25976 R002.0913;26535 R002.0875;26094 R002.0\
    897;26645 R002.0876;28094 R002.0908;28128 R002.0877;28183 R002.0898;28249 R002.0878;27406 R002\
    .0916;27431 R002.0879;28275 R002.0899;28306 R002.0880;27490 R002.0909;27740 R002.0881;28360 R0\
    02.0900;28426 R002.0882;28471 R002.0914;28526 R002.0883;28581 R002.0901;28647 R002.0884;28702 \
    R002.0910;28768 R002.0885;28834 R002.0902;28912 R002.0886"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1851795) 33554432, degreeTerms% "00403 1;0040\
    6 -1;01249 -1;02632 -1;01628 -1;02936 -1;02156 -1;03222 -1;02365 -1;03468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00406 P001.0481;01249 P001.0535;01628 P001.0525;02156 P001.0532;02365 P002.0685;02632 P001.053\
    6;02936 P001.0570;03222 P001.0534;03468 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-299917) 16777216, degreeTerms% "00403 1;00404 \
    -1;01845 -1;02632 -1;02429 -1;02936 -1;02624 -1;03222 -1;02928 -1;03468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00404 P001.0481;01845 P001.0537;02429 P001.0577;02624 P001.0573;02928 P001.0528;02632 P001.053\
    6;02936 P001.0570;03222 P001.0534;03468 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2095757) 67108864, degreeTerms% "00403 1;0041\
    5 -1;00949 -1;01628 -1;02429 -1;02936 -1;01624 -1;02365 -1;02928 -1;03468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00415 P001.0481;00949 P001.0523;01624 P002.0684;01628 P001.0525;02365 P002.0685;02429 P001.057\
    7;02928 P001.0528;02936 P001.0570;03468 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05120
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05136


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00403 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-97873) 2097152, degreeTerms% "00403 1;00409 -1;\
    01245 -1;02156 -1;02624 -1;03222 -1;01624 -1;02365 -1;02928 -1;03468 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00409 P001.0481;01245 P001.0572;01624 P002.0684;02156 P001.0532;02365 P002.0685;02624 P001.057\
    3;02928 P001.0528;03222 P001.0534;03468 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-78963) 33554432, degreeTerms% "01835 1;0183\
    7 -1;05177 -1;06212 -1;07133 -1;08660 -1;08542 -1;09092 -1;11945 -1;12021 -1;09539 -1;1254\
    8 -1;09909 -1;12676 -1;12798 -1;12962 -1;13107 -1;13321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01837 P002.0921;05177 P002.0956;06212 P002.0926;07133 P002.0940;08660 P002.0927;08542 P002.094\
    8;09092 P002.0928;11945 R002.0932;12021 P002.0929;09539 P002.0952;12548 P002.0954;09909 P002.0\
    944;12676 P002.0935;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (463907) 67108864, degreeTerms% "01835 1;0184\
    5 -1;04494 -1;06212 -1;06072 -1;08660 -1;06210 -1;09092 -1;08658 -1;12021 -1;12320 -1;1254\
    8 -1;12373 -1;12676 -1;12546 -1;12962 -1;12672 -1;13321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01845 P002.0921;04494 P002.0922;06072 P002.0923;06210 P002.0924;08658 P002.0925;06212 P002.092\
    6;08660 P002.0927;09092 P002.0928;12021 P002.0929;12320 P002.0955;12373 P002.0931;12546 P002.0\
    932;12672 P002.0933;12548 P002.0954;12676 P002.0935;12962 P002.0936;13321 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (573563) 67108864, degreeTerms% "01835 1;0184\
    1 -1;04754 -1;07133 -1;06072 -1;08660 -1;07130 -1;11945 -1;08658 -1;12021 -1;07249 -1;0990\
    9 -1;12373 -1;12676 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01841 P002.0921;04754 P002.0938;06072 P002.0923;07130 R002.0933;08658 P002.0925;07133 P002.094\
    0;08660 P002.0927;11945 R002.0932;12021 P002.0929;07249 P002.0942;12373 P002.0931;09905 P002.0\
    943;12672 P002.0933;09909 P002.0944;12676 P002.0935;13107 P002.0945;13321 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-279391) 8388608, degreeTerms% "01835 1;0183\
    8 -1;05174 -1;08542 -1;06210 -1;09092 -1;07130 -1;11945 -1;08658 -1;12021 -1;09535 -1;1279\
    8 -1;12546 -1;12962 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01838 P002.0921;05174 P002.0947;06210 P002.0924;07130 R002.0933;08658 P002.0925;08542 P002.094\
    8;09092 P002.0928;11945 R002.0932;12021 P002.0929;09535 P002.0949;12546 P002.0932;09905 P002.0\
    943;12672 P002.0933;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01835 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (357393) 67108864, degreeTerms% "01835 1;0183\
    6 -1;06054 -1;09539 -1;12320 -1;12548 -1;07249 -1;09909 -1;12373 -1;12676 -1;09535 -1;1279\
    8 -1;12546 -1;12962 -1;09905 -1;13107 -1;12672 -1;13321 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01836 P002.0921;06054 P002.0951;12320 P002.0955;07249 P002.0942;12373 P002.0931;09535 P002.094\
    9;12546 P002.0932;09905 P002.0943;12672 P002.0933;09539 P002.0952;12548 P002.0954;09909 P002.0\
    944;12676 P002.0935;12798 P002.0950;12962 P002.0936;13107 P002.0945;13321 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (676213) 33554432, degreeTerms% "01239 1;0124\
    9 -1;04064 -1;05648 -1;04309 -1;06616 -1;05390 -1;08467 -1;05949 -1;09077 -1;06138 -1;0970\
    9 -1;06551 -1;10249 -1;08762 -1;10721 -1;09003 -1;10918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01249 P002.0680;04064 P002.0681;04309 P002.0653;05390 P002.0669;05949 P002.0655;06138 P002.067\
    7;06551 P002.0657;08762 P002.0671;09003 P002.0659;05648 P002.0682;06616 P002.0661;08467 P002.0\
    673;09077 P002.0663;09709 P002.0679;10249 P002.0665;10721 P002.0675;10918 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (561223) 67108864, degreeTerms% "01239 1;0124\
    0 -1;05176 -1;05648 -1;06166 -1;06616 -1;08315 -1;08467 -1;08868 -1;09077 -1;09536 -1;0970\
    9 -1;09668 -1;10249 -1;10400 -1;10721 -1;10685 -1;10918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01240 P002.0680;05176 P002.0683;06166 P002.0660;05648 P002.0682;06616 P002.0661;08315 P002.067\
    2;08868 P002.0662;08467 P002.0673;09077 P002.0663;09536 P002.0678;09668 P002.0664;09709 P002.0\
    679;10249 P002.0665;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (9993) 524288, degreeTerms% "01239 1;01254 -1;040\
    25 -1;04309 -1;06166 -1;06616 -1;05340 -1;05949 -1;08868 -1;09077 -1;05617 -1;06551 -1;09668 -\
    1;10249 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01254 P002.0680;04025 P002.0652;04309 P002.0653;05340 P002.0654;05949 P002.0655;05617 P002.065\
    6;06551 P002.0657;08419 P002.0658;09003 P002.0659;06166 P002.0660;06616 P002.0661;08868 P002.0\
    662;09077 P002.0663;09668 P002.0664;10249 P002.0665;10685 P002.0666;10918 P002.0667"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1972509) 67108864, degreeTerms% "01239 1;01245 \
    -1;04927 -1;05390 -1;08315 -1;08467 -1;05340 -1;05949 -1;08868 -1;09077 -1;08275 -1;08762 -1;1\
    0400 -1;10721 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01245 P002.0680;04927 P002.0668;05340 P002.0654;05390 P002.0669;05949 P002.0655;08275 P002.067\
    0;08419 P002.0658;08762 P002.0671;09003 P002.0659;08315 P002.0672;08868 P002.0662;08467 P002.0\
    673;09077 P002.0663;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01239 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (1709079) 67108864, degreeTerms% "01239 1;01242 \
    -1;05144 -1;06138 -1;09536 -1;09709 -1;05617 -1;06551 -1;09668 -1;10249 -1;08275 -1;08762 -1;1\
    0400 -1;10721 -1;08419 -1;09003 -1;10685 -1;10918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01242 P002.0680;05144 P002.0676;05617 P002.0656;06138 P002.0677;06551 P002.0657;08275 P002.067\
    0;08419 P002.0658;08762 P002.0671;09003 P002.0659;09536 P002.0678;09668 P002.0664;09709 P002.0\
    679;10249 P002.0665;10400 P002.0674;10685 P002.0666;10721 P002.0675;10918 P002.0667"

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
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1881807) 67108864, degreeTerms% "05171 1;0\
    5177 -1;16298 -1;16959 -1;17049 -1;18542 -1;18145 -1;18877 -1;21978 -1;22599 -1;18242 -1;2\
    2211 -1;19088 -1;22794 -1;25691 -1;25914 -1;26052 -1;26833 -1;24146 -1;24212 -1;24741 -1;2\
    6428 -1;26497 -1;26607 -1;28129 -1;28250 -1;27435 -1;28308 -1;27748 -1;28427 -1;28527 -1;2\
    8648 -1;28769 -1;28913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05177 R002.0854;16298 R002.0855;16959 R002.0856;17049 R002.0857;18542 R002.0858;18145 R002.085\
    9;18877 R002.0860;21978 R002.0861;22599 R002.0862;18242 R002.0863;22211 R002.0864;19088 R002.0\
    865;22794 R002.0866;25691 R002.0867;25914 R002.0868;26052 R002.0869;26833 R002.0870;24146 R002\
    .0871;24212 R002.0872;24741 R002.0873;26428 R002.0874;26497 R002.0875;26607 R002.0876;28129 R0\
    02.0877;28250 R002.0878;27435 R002.0879;28308 R002.0880;27748 R002.0881;28427 R002.0882;28527 \
    R002.0883;28648 R002.0884;28769 R002.0885;28913 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-922473) 16777216, degreeTerms% "05171 1;05\
    176 -1;16415 -1;16959 -1;18386 -1;18542 -1;18431 -1;18877 -1;22522 -1;22599 -1;22068 -1;22\
    211 -1;22696 -1;22794 -1;25856 -1;25914 -1;26767 -1;26833 -1;22145 -1;24212 -1;25738 -1;26\
    428 -1;26070 -1;26607 -1;28184 -1;28250 -1;28277 -1;28308 -1;28361 -1;28427 -1;28582 -1;28\
    648 -1;28835 -1;28913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05176 R002.0854;16415 R002.0887;16959 R002.0856;18386 R002.0928;18542 R002.0858;18431 R002.088\
    9;18877 R002.0860;22522 R002.0929;22599 R002.0862;22068 R002.0891;22211 R002.0864;22696 R002.0\
    892;22794 R002.0866;25856 R002.0920;25914 R002.0868;26767 R002.0894;26833 R002.0870;22145 R002\
    .0895;24212 R002.0872;25738 R002.0896;26428 R002.0874;26070 R002.0897;26607 R002.0876;28184 R0\
    02.0898;28250 R002.0878;28277 R002.0899;28308 R002.0880;28361 R002.0900;28427 R002.0882;28582 \
    R002.0901;28648 R002.0884;28835 R002.0902;28913 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (104525) 16777216, degreeTerms% "05171 1;05175 -\
    1;16701 -1;17049 -1;18386 -1;18542 -1;21843 -1;21978 -1;22522 -1;22599 -1;18953 -1;19088 -1;22\
    696 -1;22794 -1;26012 -1;26052 -1;26767 -1;26833 -1;24488 -1;24741 -1;25738 -1;26428 -1;28095 \
    -1;28129 -1;28184 -1;28250 -1;27482 -1;27748 -1;28361 -1;28427 -1;28703 -1;28769 -1;28835 -1;2\
    8913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05175 R002.0854;16701 R002.0903;17049 R002.0857;18386 R002.0928;18542 R002.0858;21843 R002.090\
    4;21978 R002.0861;22522 R002.0929;22599 R002.0862;18953 R002.0905;19088 R002.0865;22696 R002.0\
    892;22794 R002.0866;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;24488 R002\
    .0907;24741 R002.0873;25738 R002.0896;26428 R002.0874;28095 R002.0908;28129 R002.0877;28184 R0\
    02.0898;28250 R002.0878;27482 R002.0909;27748 R002.0881;28361 R002.0900;28427 R002.0882;28703 \
    R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (1074371) 67108864, degreeTerms% "05171 1;05\
    174 -1;17939 -1;18145 -1;18431 -1;18877 -1;21843 -1;21978 -1;22522 -1;22599 -1;25639 -1;25\
    691 -1;25856 -1;25914 -1;26012 -1;26052 -1;26767 -1;26833 -1;25958 -1;26497 -1;26070 -1;26\
    607 -1;28095 -1;28129 -1;28184 -1;28250 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28\
    769 -1;28835 -1;28913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05174 R002.0854;17939 R002.0911;18145 R002.0859;18431 R002.0889;18877 R002.0860;21843 R002.090\
    4;21978 R002.0861;22522 R002.0929;22599 R002.0862;25639 R002.0912;25691 R002.0867;25856 R002.0\
    920;25914 R002.0868;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;25958 R002\
    .0913;26497 R002.0875;26070 R002.0897;26607 R002.0876;28095 R002.0908;28129 R002.0877;28184 R0\
    02.0898;28250 R002.0878;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 \
    R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1047943) 67108864, degreeTerms% "05171 1;05\
    173 -1;18016 -1;18242 -1;22068 -1;22211 -1;18953 -1;19088 -1;22696 -1;22794 -1;25639 -1;25\
    691 -1;25856 -1;25914 -1;26012 -1;26052 -1;26767 -1;26833 -1;27403 -1;27435 -1;28277 -1;28\
    308 -1;27482 -1;27748 -1;28361 -1;28427 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28\
    769 -1;28835 -1;28913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05173 R002.0854;18016 R002.0915;18242 R002.0863;22068 R002.0891;22211 R002.0864;18953 R002.090\
    5;19088 R002.0865;22696 R002.0892;22794 R002.0866;25639 R002.0912;25691 R002.0867;25856 R002.0\
    920;25914 R002.0868;26012 R002.0906;26052 R002.0869;26767 R002.0894;26833 R002.0870;27403 R002\
    .0922;27435 R002.0879;28277 R002.0899;28308 R002.0880;27482 R002.0909;27748 R002.0881;28361 R0\
    02.0900;28427 R002.0882;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 \
    R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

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

end EN.Certificate.ReplayDegreeRows.Rows05136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05152


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05171 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1030767) 16777216, degreeTerms% "05171 1;05172 -\
    1;21785 -1;24146 -1;22145 -1;24212 -1;24488 -1;24741 -1;25738 -1;26428 -1;25958 -1;26497 -1;26\
    070 -1;26607 -1;28095 -1;28129 -1;28184 -1;28250 -1;27403 -1;27435 -1;28277 -1;28308 -1;27482 \
    -1;27748 -1;28361 -1;28427 -1;28472 -1;28527 -1;28582 -1;28648 -1;28703 -1;28769 -1;28835 -1;2\
    8913 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05172 R002.0854;21785 R002.0917;24146 R002.0871;22145 R002.0895;24212 R002.0872;24488 R002.090\
    7;24741 R002.0873;25738 R002.0896;26428 R002.0874;25958 R002.0913;26497 R002.0875;26070 R002.0\
    897;26607 R002.0876;28095 R002.0908;28129 R002.0877;28184 R002.0898;28250 R002.0878;27403 R002\
    .0922;27435 R002.0879;28277 R002.0899;28308 R002.0880;27482 R002.0909;27748 R002.0881;28361 R0\
    02.0900;28427 R002.0882;28472 R002.0914;28527 R002.0883;28582 R002.0901;28648 R002.0884;28703 \
    R002.0910;28769 R002.0885;28835 R002.0902;28913 R002.0886"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-4061691) 67108864, degreeTerms% "01851 1;01853 \
    -1;05184 -1;06226 -1;07153 -1;08674 -1;08548 -1;09103 -1;11950 -1;12032 -1;09572 -1;12553 -1;0\
    9944 -1;12708 -1;12808 -1;12968 -1;13117 -1;13327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01853 P002.0921;05184 P002.0956;06226 P002.0926;07153 P002.0940;08674 P002.0927;08548 P002.094\
    8;09103 P002.0928;11950 R002.0932;12032 P002.0929;09572 P002.0952;12553 P002.0954;09944 P002.0\
    944;12708 P002.0935;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1056419) 16777216, degreeTerms% "01851 1;01861 \
    -1;04500 -1;06226 -1;06084 -1;08674 -1;06224 -1;09103 -1;08672 -1;12032 -1;12294 -1;12553 -1;1\
    2396 -1;12708 -1;12551 -1;12968 -1;12704 -1;13327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01861 P002.0921;04500 P002.0922;06084 P002.0923;06224 P002.0924;08672 P002.0925;06226 P002.092\
    6;08674 P002.0927;09103 P002.0928;12032 P002.0929;12294 P002.0930;12396 P002.0931;12551 P002.0\
    953;12704 P002.0933;12553 P002.0954;12708 P002.0935;12968 P002.0936;13327 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-355525) 16777216, degreeTerms% "01851 1;01857 -\
    1;04773 -1;07153 -1;06084 -1;08674 -1;07150 -1;11950 -1;08672 -1;12032 -1;07260 -1;09944 -1;12\
    396 -1;12708 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01857 P002.0921;04773 P002.0938;06084 P002.0923;07150 R002.0933;08672 P002.0925;07153 P002.094\
    0;08674 P002.0927;11950 R002.0932;12032 P002.0929;07260 P002.0942;12396 P002.0931;09940 P002.0\
    943;12704 P002.0933;09944 P002.0944;12708 P002.0935;13117 P002.0945;13327 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2377645) 67108864, degreeTerms% "01851 1;01854 \
    -1;05181 -1;08548 -1;06224 -1;09103 -1;07150 -1;11950 -1;08672 -1;12032 -1;09568 -1;12808 -1;1\
    2551 -1;12968 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01854 P002.0921;05181 P002.0947;06224 P002.0924;07150 R002.0933;08672 P002.0925;08548 P002.094\
    8;09103 P002.0928;11950 R002.0932;12032 P002.0929;09568 P002.0949;12551 P002.0953;09940 P002.0\
    943;12704 P002.0933;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01851 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-16533) 16777216, degreeTerms% "01851 1;0185\
    2 -1;05990 -1;09572 -1;12294 -1;12553 -1;07260 -1;09944 -1;12396 -1;12708 -1;09568 -1;1280\
    8 -1;12551 -1;12968 -1;09940 -1;13117 -1;12704 -1;13327 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01852 P002.0921;05990 P002.0951;12294 P002.0930;07260 P002.0942;12396 P002.0931;09568 P002.094\
    9;12551 P002.0953;09940 P002.0943;12704 P002.0933;09572 P002.0952;12553 P002.0954;09944 P002.0\
    944;12708 P002.0935;12808 P002.0950;12968 P002.0936;13117 P002.0945;13327 P002.0937"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4967325) 67108864, degreeTerms% "05178 1;05\
    184 -1;16299 -1;16961 -1;17051 -1;18544 -1;18146 -1;18879 -1;21979 -1;22601 -1;18244 -1;22\
    214 -1;19091 -1;22798 -1;25693 -1;25915 -1;26056 -1;26834 -1;24147 -1;24214 -1;24744 -1;26\
    430 -1;26498 -1;26608 -1;28130 -1;28251 -1;27439 -1;28309 -1;27752 -1;28428 -1;28528 -1;28\
    649 -1;28770 -1;28914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05184 R002.0854;16299 R002.0855;16961 R002.0856;17051 R002.0857;18544 R002.0858;18146 R002.085\
    9;18879 R002.0860;21979 R002.0861;22601 R002.0862;18244 R002.0863;22214 R002.0864;19091 R002.0\
    865;22798 R002.0866;25693 R002.0867;25915 R002.0868;26056 R002.0869;26834 R002.0870;24147 R002\
    .0871;24214 R002.0872;24744 R002.0873;26430 R002.0874;26498 R002.0875;26608 R002.0876;28130 R0\
    02.0877;28251 R002.0878;27439 R002.0879;28309 R002.0934;27752 R002.0881;28428 R002.0882;28528 \
    R002.0883;28649 R002.0884;28770 R002.0885;28914 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-4067637) 67108864, degreeTerms% "05178 1;05\
    183 -1;16416 -1;16961 -1;18388 -1;18544 -1;18433 -1;18879 -1;22524 -1;22601 -1;22070 -1;22\
    214 -1;22700 -1;22798 -1;25857 -1;25915 -1;26768 -1;26834 -1;22147 -1;24214 -1;25740 -1;26\
    430 -1;26071 -1;26608 -1;28185 -1;28251 -1;28278 -1;28309 -1;28362 -1;28428 -1;28583 -1;28\
    649 -1;28836 -1;28914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05183 R002.0854;16416 R002.0887;16961 R002.0856;18388 R002.0928;18544 R002.0858;18433 R002.088\
    9;18879 R002.0860;22524 R002.0929;22601 R002.0862;22070 R002.0891;22214 R002.0864;22700 R002.0\
    892;22798 R002.0866;25857 R002.0920;25915 R002.0868;26768 R002.0894;26834 R002.0870;22147 R002\
    .0895;24214 R002.0872;25740 R002.0896;26430 R002.0874;26071 R002.0897;26608 R002.0876;28185 R0\
    02.0898;28251 R002.0878;28278 R002.0935;28309 R002.0934;28362 R002.0900;28428 R002.0882;28583 \
    R002.0901;28649 R002.0884;28836 R002.0902;28914 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (271503) 67108864, degreeTerms% "05178 1;0518\
    2 -1;16706 -1;17051 -1;18388 -1;18544 -1;21844 -1;21979 -1;22524 -1;22601 -1;18956 -1;1909\
    1 -1;22700 -1;22798 -1;26016 -1;26056 -1;26768 -1;26834 -1;24494 -1;24744 -1;25740 -1;2643\
    0 -1;28096 -1;28130 -1;28185 -1;28251 -1;27487 -1;27752 -1;28362 -1;28428 -1;28704 -1;2877\
    0 -1;28836 -1;28914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05182 R002.0854;16706 R002.0903;17051 R002.0857;18388 R002.0928;18544 R002.0858;21844 R002.090\
    4;21979 R002.0861;22524 R002.0929;22601 R002.0862;18956 R002.0905;19091 R002.0865;22700 R002.0\
    892;22798 R002.0866;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;24494 R002\
    .0907;24744 R002.0873;25740 R002.0896;26430 R002.0874;28096 R002.0908;28130 R002.0877;28185 R0\
    02.0898;28251 R002.0878;27487 R002.0909;27752 R002.0881;28362 R002.0900;28428 R002.0882;28704 \
    R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (2415763) 67108864, degreeTerms% "05178 1;05181 -\
    1;17940 -1;18146 -1;18433 -1;18879 -1;21844 -1;21979 -1;22524 -1;22601 -1;25636 -1;25693 -1;25\
    857 -1;25915 -1;26016 -1;26056 -1;26768 -1;26834 -1;25959 -1;26498 -1;26071 -1;26608 -1;28096 \
    -1;28130 -1;28185 -1;28251 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;2\
    8914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05181 R002.0854;17940 R002.0911;18146 R002.0859;18433 R002.0889;18879 R002.0860;21844 R002.090\
    4;21979 R002.0861;22524 R002.0929;22601 R002.0862;25636 R002.0927;25693 R002.0867;25857 R002.0\
    920;25915 R002.0868;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;25959 R002\
    .0913;26498 R002.0875;26071 R002.0897;26608 R002.0876;28096 R002.0908;28130 R002.0877;28185 R0\
    02.0898;28251 R002.0878;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 \
    R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (302043) 33554432, degreeTerms% "05178 1;05180 -\
    1;18011 -1;18244 -1;22070 -1;22214 -1;18956 -1;19091 -1;22700 -1;22798 -1;25636 -1;25693 -1;25\
    857 -1;25915 -1;26016 -1;26056 -1;26768 -1;26834 -1;27408 -1;27439 -1;28278 -1;28309 -1;27487 \
    -1;27752 -1;28362 -1;28428 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;2\
    8914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05180 R002.0854;18011 R002.0915;18244 R002.0863;22070 R002.0891;22214 R002.0864;18956 R002.090\
    5;19091 R002.0865;22700 R002.0892;22798 R002.0866;25636 R002.0927;25693 R002.0867;25857 R002.0\
    920;25915 R002.0868;26016 R002.0906;26056 R002.0869;26768 R002.0894;26834 R002.0870;27408 R002\
    .0922;27439 R002.0879;28278 R002.0935;28309 R002.0934;27487 R002.0909;27752 R002.0881;28362 R0\
    02.0900;28428 R002.0882;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 \
    R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05178 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (551475) 33554432, degreeTerms% "05178 1;05179 -\
    1;21786 -1;24147 -1;22147 -1;24214 -1;24494 -1;24744 -1;25740 -1;26430 -1;25959 -1;26498 -1;26\
    071 -1;26608 -1;28096 -1;28130 -1;28185 -1;28251 -1;27408 -1;27439 -1;28278 -1;28309 -1;27487 \
    -1;27752 -1;28362 -1;28428 -1;28473 -1;28528 -1;28583 -1;28649 -1;28704 -1;28770 -1;28836 -1;2\
    8914 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05179 R002.0854;21786 R002.0917;24147 R002.0871;22147 R002.0895;24214 R002.0872;24494 R002.090\
    7;24744 R002.0873;25740 R002.0896;26430 R002.0874;25959 R002.0913;26498 R002.0875;26071 R002.0\
    897;26608 R002.0876;28096 R002.0908;28130 R002.0877;28185 R002.0898;28251 R002.0878;27408 R002\
    .0922;27439 R002.0879;28278 R002.0935;28309 R002.0934;27487 R002.0909;27752 R002.0881;28362 R0\
    02.0900;28428 R002.0882;28473 R002.0914;28528 R002.0883;28583 R002.0901;28649 R002.0884;28704 \
    R002.0910;28770 R002.0885;28836 R002.0902;28914 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-403575) 33554432, degreeTerms% "00333 1;00336 \
    -1;01194 -1;02653 -1;01568 -1;02950 -1;02072 -1;03130 -1;02312 -1;03376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00336 P001.0481;01194 P001.0535;01568 P001.0525;02072 P001.0532;02312 P002.0685;02653 P001.053\
    6;02950 P001.0529;03130 P001.0534;03376 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-172691) 67108864, degreeTerms% "00333 1;00334 \
    -1;01881 -1;02653 -1;02441 -1;02950 -1;02569 -1;03130 -1;02823 -1;03376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00334 P001.0481;01881 P001.0537;02441 P001.0527;02569 P001.0573;02823 P001.0528;02653 P001.053\
    6;02950 P001.0529;03130 P001.0534;03376 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-57155) 2097152, degreeTerms% "00333 1;0035\
    2 -1;00912 -1;01568 -1;02441 -1;02950 -1;01487 -1;02312 -1;02823 -1;03376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00352 P001.0481;00912 P001.0523;01487 P002.0684;01568 P001.0525;02312 P002.0685;02441 P001.052\
    7;02823 P001.0528;02950 P001.0529;03376 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00333 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3888245) 67108864, degreeTerms% "00333 1;0034\
    2 -1;01148 -1;02072 -1;02569 -1;03130 -1;01487 -1;02312 -1;02823 -1;03376 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00342 P001.0481;01148 P001.0572;01487 P002.0684;02072 P001.0532;02312 P002.0685;02569 P001.057\
    3;02823 P001.0528;03130 P001.0534;03376 P001.0530"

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

end EN.Certificate.ReplayDegreeRows.Rows05152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05168


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-630437) 33554432, degreeTerms% "01867 1;01869 -\
    1;05191 -1;06254 -1;07140 -1;08695 -1;08560 -1;09115 -1;11955 -1;12044 -1;09546 -1;12554 -1;09\
    916 -1;12683 -1;12761 -1;12974 -1;13070 -1;13333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01869 P002.0921;05191 P002.0956;06254 P002.0926;07140 P002.0940;08695 P002.0927;08560 P002.094\
    8;09115 P002.0928;11955 R002.0932;12044 P002.0929;09546 P002.0952;12554 P002.0934;09916 P002.0\
    944;12683 P002.0935;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-509877) 67108864, degreeTerms% "01867 1;01881 -\
    1;04505 -1;06254 -1;06090 -1;08695 -1;06231 -1;09115 -1;08679 -1;12044 -1;12293 -1;12554 -1;12\
    342 -1;12683 -1;12522 -1;12974 -1;12601 -1;13333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01881 P002.0921;04505 P002.0922;06090 P002.0923;06231 P002.0924;08679 P002.0925;06254 P002.092\
    6;08695 P002.0927;09115 P002.0928;12044 P002.0929;12293 P002.0955;12342 P002.0931;12522 P002.0\
    932;12601 P002.0933;12554 P002.0934;12683 P002.0935;12974 P002.0936;13333 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (697767) 33554432, degreeTerms% "01867 1;0187\
    6 -1;04760 -1;07140 -1;06090 -1;08695 -1;07104 -1;11955 -1;08679 -1;12044 -1;07229 -1;0991\
    6 -1;12342 -1;12683 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01876 P002.0921;04760 P002.0938;06090 P002.0923;07104 R002.0933;08679 P002.0925;07140 P002.094\
    0;08695 P002.0927;11955 R002.0932;12044 P002.0929;07229 P002.0942;12342 P002.0931;09814 P002.0\
    943;12601 P002.0933;09916 P002.0944;12683 P002.0935;13070 P002.0945;13333 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1384291) 33554432, degreeTerms% "01867 1;01872 \
    -1;05090 -1;08560 -1;06231 -1;09115 -1;07104 -1;11955 -1;08679 -1;12044 -1;09514 -1;12761 -1;1\
    2522 -1;12974 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01872 P002.0921;05090 P002.0947;06231 P002.0924;07104 R002.0933;08679 P002.0925;08560 P002.094\
    8;09115 P002.0928;11955 R002.0932;12044 P002.0929;09514 P002.0949;12522 P002.0932;09814 P002.0\
    943;12601 P002.0933;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01867 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-489285) 67108864, degreeTerms% "01867 1;01868 -\
    1;06040 -1;09546 -1;12293 -1;12554 -1;07229 -1;09916 -1;12342 -1;12683 -1;09514 -1;12761 -1;12\
    522 -1;12974 -1;09814 -1;13070 -1;12601 -1;13333 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01868 P002.0921;06040 P002.0951;12293 P002.0955;07229 P002.0942;12342 P002.0931;09514 P002.094\
    9;12522 P002.0932;09814 P002.0943;12601 P002.0933;09546 P002.0952;12554 P002.0934;09916 P002.0\
    944;12683 P002.0935;12761 P002.0950;12974 P002.0936;13070 P002.0945;13333 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-676453) 67108864, degreeTerms% "01184 1;01194 -\
    1;04058 -1;05655 -1;04286 -1;06623 -1;05376 -1;08447 -1;05919 -1;09057 -1;06113 -1;09716 -1;06\
    516 -1;10255 -1;08720 -1;10714 -1;08977 -1;10899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01194 P002.0680;04058 P002.0681;04286 P002.0653;05376 P002.0669;05919 P002.0655;06113 P002.067\
    7;06516 P002.0657;08720 P002.0671;08977 P002.0659;05655 P002.0682;06623 P002.0661;08447 P002.0\
    673;09057 P002.0663;09716 P002.0679;10255 P002.0687;10714 P002.0675;10899 P002.0667"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (1381973) 67108864, degreeTerms% "01184 1;01185 -\
    1;05190 -1;05655 -1;06179 -1;06623 -1;08303 -1;08447 -1;08847 -1;09057 -1;09543 -1;09716 -1;09\
    674 -1;10255 -1;10381 -1;10714 -1;10664 -1;10899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01185 P002.0680;05190 P002.0683;06179 P002.0660;05655 P002.0682;06623 P002.0661;08303 P002.067\
    2;08847 P002.0662;08447 P002.0673;09057 P002.0663;09543 P002.0678;09674 P002.0686;09716 P002.0\
    679;10255 P002.0687;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-10647) 4194304, degreeTerms% "01184 1;01199 -1;\
    04006 -1;04286 -1;06179 -1;06623 -1;05277 -1;05919 -1;08847 -1;09057 -1;05589 -1;06516 -1;0967\
    4 -1;10255 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01199 P002.0680;04006 P002.0652;04286 P002.0653;05277 P002.0654;05919 P002.0655;05589 P002.065\
    6;06516 P002.0657;08399 P002.0658;08977 P002.0659;06179 P002.0660;06623 P002.0661;08847 P002.0\
    662;09057 P002.0663;09674 P002.0686;10255 P002.0687;10664 P002.0666;10899 P002.0667"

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
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1361441) 33554432, degreeTerms% "01184 1;01190 \
    -1;04915 -1;05376 -1;08303 -1;08447 -1;05277 -1;05919 -1;08847 -1;09057 -1;08240 -1;08720 -1;1\
    0381 -1;10714 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01190 P002.0680;04915 P002.0688;05277 P002.0654;05376 P002.0669;05919 P002.0655;08240 P002.068\
    9;08399 P002.0658;08720 P002.0671;08977 P002.0659;08303 P002.0672;08847 P002.0662;08447 P002.0\
    673;09057 P002.0663;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01184 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (587473) 33554432, degreeTerms% "01184 1;0118\
    7 -1;05116 -1;06113 -1;09543 -1;09716 -1;05589 -1;06516 -1;09674 -1;10255 -1;08240 -1;0872\
    0 -1;10381 -1;10714 -1;08399 -1;08977 -1;10664 -1;10899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01187 P002.0680;05116 P002.0676;05589 P002.0656;06113 P002.0677;06516 P002.0657;08240 P002.068\
    9;08399 P002.0658;08720 P002.0671;08977 P002.0659;09543 P002.0678;09674 P002.0686;09716 P002.0\
    679;10255 P002.0687;10381 P002.0674;10664 P002.0666;10714 P002.0675;10899 P002.0667"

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
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1808235) 67108864, degreeTerms% "05185 1;0\
    5191 -1;16300 -1;16962 -1;17050 -1;18546 -1;18147 -1;18880 -1;21980 -1;22603 -1;18243 -1;2\
    2212 -1;19089 -1;22795 -1;25687 -1;25916 -1;26053 -1;26835 -1;24151 -1;24219 -1;24743 -1;2\
    6436 -1;26505 -1;26615 -1;28131 -1;28252 -1;27436 -1;28309 -1;27749 -1;28429 -1;28529 -1;2\
    8650 -1;28771 -1;28915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05191 R002.0854;16300 R002.0855;16962 R002.0856;17050 R002.0857;18546 R002.0858;18147 R002.085\
    9;18880 R002.0860;21980 R002.0861;22603 R002.0862;18243 R002.0863;22212 R002.0864;19089 R002.0\
    865;22795 R002.0866;25687 R002.0867;25916 R002.0868;26053 R002.0869;26835 R002.0870;24151 R002\
    .0871;24219 R002.0872;24743 R002.0873;26436 R002.0874;26505 R002.0875;26615 R002.0876;28131 R0\
    02.0877;28252 R002.0878;27436 R002.0879;28309 R002.0880;27749 R002.0881;28429 R002.0882;28529 \
    R002.0883;28650 R002.0884;28771 R002.0885;28915 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (131383) 67108864, degreeTerms% "05185 1;05190 -\
    1;16420 -1;16962 -1;18392 -1;18546 -1;18437 -1;18880 -1;22528 -1;22603 -1;22069 -1;22212 -1;22\
    698 -1;22795 -1;25860 -1;25916 -1;26769 -1;26835 -1;22152 -1;24219 -1;25745 -1;26436 -1;26076 \
    -1;26615 -1;28186 -1;28252 -1;28278 -1;28309 -1;28363 -1;28429 -1;28584 -1;28650 -1;28837 -1;2\
    8915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05190 R002.0854;16420 R002.0887;16962 R002.0856;18392 R002.0928;18546 R002.0858;18437 R002.088\
    9;18880 R002.0860;22528 R002.0929;22603 R002.0862;22069 R002.0891;22212 R002.0864;22698 R002.0\
    892;22795 R002.0866;25860 R002.0920;25916 R002.0868;26769 R002.0894;26835 R002.0870;22152 R002\
    .0895;24219 R002.0872;25745 R002.0896;26436 R002.0874;26076 R002.0897;26615 R002.0876;28186 R0\
    02.0898;28252 R002.0878;28278 R002.0899;28309 R002.0880;28363 R002.0900;28429 R002.0882;28584 \
    R002.0901;28650 R002.0884;28837 R002.0902;28915 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (670411) 67108864, degreeTerms% "05185 1;05189 -\
    1;16702 -1;17050 -1;18392 -1;18546 -1;21845 -1;21980 -1;22528 -1;22603 -1;18955 -1;19089 -1;22\
    698 -1;22795 -1;26013 -1;26053 -1;26769 -1;26835 -1;24490 -1;24743 -1;25745 -1;26436 -1;28097 \
    -1;28131 -1;28186 -1;28252 -1;27483 -1;27749 -1;28363 -1;28429 -1;28705 -1;28771 -1;28837 -1;2\
    8915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05189 R002.0854;16702 R002.0903;17050 R002.0857;18392 R002.0928;18546 R002.0858;21845 R002.090\
    4;21980 R002.0861;22528 R002.0929;22603 R002.0862;18955 R002.0905;19089 R002.0865;22698 R002.0\
    892;22795 R002.0866;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;24490 R002\
    .0907;24743 R002.0873;25745 R002.0896;26436 R002.0874;28097 R002.0908;28131 R002.0877;28186 R0\
    02.0898;28252 R002.0878;27483 R002.0909;27749 R002.0881;28363 R002.0900;28429 R002.0882;28705 \
    R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (321367) 33554432, degreeTerms% "05185 1;05188 -\
    1;17933 -1;18147 -1;18437 -1;18880 -1;21845 -1;21980 -1;22528 -1;22603 -1;25638 -1;25687 -1;25\
    860 -1;25916 -1;26013 -1;26053 -1;26769 -1;26835 -1;25962 -1;26505 -1;26076 -1;26615 -1;28097 \
    -1;28131 -1;28186 -1;28252 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;28771 -1;28837 -1;2\
    8915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05188 R002.0854;17933 R002.0930;18147 R002.0859;18437 R002.0889;18880 R002.0860;21845 R002.090\
    4;21980 R002.0861;22528 R002.0929;22603 R002.0862;25638 R002.0912;25687 R002.0867;25860 R002.0\
    920;25916 R002.0868;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;25962 R002\
    .0931;26505 R002.0875;26076 R002.0897;26615 R002.0876;28097 R002.0908;28131 R002.0877;28186 R0\
    02.0898;28252 R002.0878;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 \
    R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (640535) 33554432, degreeTerms% "05185 1;05187 -\
    1;18017 -1;18243 -1;22069 -1;22212 -1;18955 -1;19089 -1;22698 -1;22795 -1;25638 -1;25687 -1;25\
    860 -1;25916 -1;26013 -1;26053 -1;26769 -1;26835 -1;27404 -1;27436 -1;28278 -1;28309 -1;27483 \
    -1;27749 -1;28363 -1;28429 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;28771 -1;28837 -1;2\
    8915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05187 R002.0854;18017 R002.0915;18243 R002.0863;22069 R002.0891;22212 R002.0864;18955 R002.090\
    5;19089 R002.0865;22698 R002.0892;22795 R002.0866;25638 R002.0912;25687 R002.0867;25860 R002.0\
    920;25916 R002.0868;26013 R002.0906;26053 R002.0869;26769 R002.0894;26835 R002.0870;27404 R002\
    .0922;27436 R002.0879;28278 R002.0899;28309 R002.0880;27483 R002.0909;27749 R002.0881;28363 R0\
    02.0900;28429 R002.0882;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 \
    R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05185 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3515175) 67108864, degreeTerms% "05185 1;0\
    5186 -1;21791 -1;24151 -1;22152 -1;24219 -1;24490 -1;24743 -1;25745 -1;26436 -1;25962 -1;2\
    6505 -1;26076 -1;26615 -1;28097 -1;28131 -1;28186 -1;28252 -1;27404 -1;27436 -1;28278 -1;2\
    8309 -1;27483 -1;27749 -1;28363 -1;28429 -1;28474 -1;28529 -1;28584 -1;28650 -1;28705 -1;2\
    8771 -1;28837 -1;28915 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05186 R002.0854;21791 R002.0917;24151 R002.0871;22152 R002.0895;24219 R002.0872;24490 R002.090\
    7;24743 R002.0873;25745 R002.0896;26436 R002.0874;25962 R002.0931;26505 R002.0875;26076 R002.0\
    897;26615 R002.0876;28097 R002.0908;28131 R002.0877;28186 R002.0898;28252 R002.0878;27404 R002\
    .0922;27436 R002.0879;28278 R002.0899;28309 R002.0880;27483 R002.0909;27749 R002.0881;28363 R0\
    02.0900;28429 R002.0882;28474 R002.0914;28529 R002.0883;28584 R002.0901;28650 R002.0884;28705 \
    R002.0910;28771 R002.0885;28837 R002.0902;28915 R002.0886"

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

end EN.Certificate.ReplayDegreeRows.Rows05168
end
end

/- ENReplay.Batches.Degree.B0081 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05184


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (1957491) 67108864, degreeTerms% "01904 1;01906 -\
    1;05198 -1;06303 -1;07213 -1;08765 -1;08574 -1;09128 -1;11967 -1;12064 -1;09606 -1;12570 -1;10\
    049 -1;12738 -1;12820 -1;12987 -1;13129 -1;13346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01906 P002.0921;05198 P002.0956;06303 P002.0926;07213 P002.0940;08765 P002.0927;08574 P002.094\
    8;09128 P002.0928;11967 R002.0932;12064 P002.0929;09606 P003.0962;12570 P002.0954;10049 P002.0\
    944;12738 P002.0958;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1475125) 33554432, degreeTerms% "01904 1;01914 \
    -1;04517 -1;06303 -1;06140 -1;08765 -1;06301 -1;09128 -1;08763 -1;12064 -1;12288 -1;12570 -1;1\
    2435 -1;12738 -1;12568 -1;12987 -1;12737 -1;13346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01914 P002.0921;04517 P002.0922;06140 P002.0923;06301 P002.0924;08763 P002.0925;06303 P002.092\
    6;08765 P002.0927;09128 P002.0928;12064 P002.0929;12288 P002.0930;12435 P002.0931;12568 P002.0\
    953;12737 P002.0957;12570 P002.0954;12738 P002.0958;12987 P002.0936;13346 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1204833) 33554432, degreeTerms% "01904 1;01910 \
    -1;04837 -1;07213 -1;06140 -1;08765 -1;07210 -1;11967 -1;08763 -1;12064 -1;07278 -1;10049 -1;1\
    2435 -1;12738 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01910 P002.0921;04837 P002.0938;06140 P002.0923;07210 R002.0933;08763 P002.0925;07213 P002.094\
    0;08765 P002.0927;11967 R002.0932;12064 P002.0929;07278 P002.0942;12435 P002.0931;10045 P002.0\
    943;12737 P002.0957;10049 P002.0944;12738 P002.0958;13129 P002.0959;13346 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-7530601) 33554432, degreeTerms% "01904 1;01907 \
    -1;05195 -1;08574 -1;06301 -1;09128 -1;07210 -1;11967 -1;08763 -1;12064 -1;09601 -1;12820 -1;1\
    2568 -1;12987 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01907 P002.0921;05195 P002.0947;06301 P002.0924;07210 R002.0933;08763 P002.0925;08574 P002.094\
    8;09128 P002.0928;11967 R002.0932;12064 P002.0929;09601 P003.0960;12568 P002.0953;10045 P002.0\
    943;12737 P002.0957;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-84805) 67108864, degreeTerms% "01904 1;0190\
    5 -1;05971 -1;09606 -1;12288 -1;12570 -1;07278 -1;10049 -1;12435 -1;12738 -1;09601 -1;1282\
    0 -1;12568 -1;12987 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01905 P002.0921;05971 P002.0951;12288 P002.0930;07278 P002.0942;12435 P002.0931;09601 P003.096\
    0;12568 P002.0953;10045 P002.0943;12737 P002.0957;09606 P003.0962;12570 P002.0954;10049 P002.0\
    944;12738 P002.0958;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-147217) 16777216, degreeTerms% "05192 1;05198 -\
    1;16301 -1;16966 -1;17055 -1;18551 -1;18149 -1;18882 -1;21982 -1;22605 -1;18249 -1;22223 -1;19\
    097 -1;22808 -1;25694 -1;25917 -1;26060 -1;26836 -1;24153 -1;24221 -1;24753 -1;26438 -1;26506 \
    -1;26616 -1;28132 -1;28253 -1;27443 -1;28310 -1;27756 -1;28430 -1;28530 -1;28651 -1;28772 -1;2\
    8916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05198 R002.0854;16301 R002.0855;16966 R002.0856;17055 R002.0857;18551 R002.0858;18149 R002.085\
    9;18882 R002.0860;21982 R002.0861;22605 R002.0862;18249 R002.0863;22223 R002.0864;19097 R002.0\
    865;22808 R002.0866;25694 R002.0867;25917 R002.0868;26060 R002.0869;26836 R002.0870;24153 R002\
    .0871;24221 R002.0872;24753 R002.0873;26438 R002.0874;26506 R002.0875;26616 R002.0876;28132 R0\
    02.0877;28253 R002.0878;27443 R002.0879;28310 R002.0934;27756 R002.0881;28430 R002.0882;28530 \
    R002.0883;28651 R002.0884;28772 R002.0885;28916 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-80289) 67108864, degreeTerms% "05192 1;0519\
    7 -1;16421 -1;16966 -1;18400 -1;18551 -1;18446 -1;18882 -1;22538 -1;22605 -1;22075 -1;2222\
    3 -1;22707 -1;22808 -1;25861 -1;25917 -1;26770 -1;26836 -1;22160 -1;24221 -1;25755 -1;2643\
    8 -1;26078 -1;26616 -1;28187 -1;28253 -1;28279 -1;28310 -1;28364 -1;28430 -1;28585 -1;2865\
    1 -1;28838 -1;28916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05197 R002.0854;16421 R002.0887;16966 R002.0856;18400 R002.0928;18551 R002.0858;18446 R002.088\
    9;18882 R002.0860;22538 R002.0929;22605 R002.0862;22075 R002.0891;22223 R002.0864;22707 R002.0\
    892;22808 R002.0866;25861 R002.0920;25917 R002.0868;26770 R002.0894;26836 R002.0870;22160 R002\
    .0895;24221 R002.0872;25755 R002.0896;26438 R002.0874;26078 R002.0897;26616 R002.0876;28187 R0\
    02.0898;28253 R002.0878;28279 R002.0935;28310 R002.0934;28364 R002.0900;28430 R002.0882;28585 \
    R002.0901;28651 R002.0884;28838 R002.0902;28916 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-13017) 4194304, degreeTerms% "05192 1;0519\
    6 -1;16721 -1;17055 -1;18400 -1;18551 -1;21848 -1;21982 -1;22538 -1;22605 -1;18960 -1;1909\
    7 -1;22707 -1;22808 -1;26026 -1;26060 -1;26770 -1;26836 -1;24515 -1;24753 -1;25755 -1;2643\
    8 -1;28098 -1;28132 -1;28187 -1;28253 -1;27507 -1;27756 -1;28364 -1;28430 -1;28706 -1;2877\
    2 -1;28838 -1;28916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05196 R002.0854;16721 R002.0903;17055 R002.0857;18400 R002.0928;18551 R002.0858;21848 R002.090\
    4;21982 R002.0861;22538 R002.0929;22605 R002.0862;18960 R002.0905;19097 R002.0865;22707 R002.0\
    892;22808 R002.0866;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;24515 R002\
    .0907;24753 R002.0873;25755 R002.0896;26438 R002.0874;28098 R002.0908;28132 R002.0877;28187 R0\
    02.0898;28253 R002.0878;27507 R002.0909;27756 R002.0881;28364 R002.0900;28430 R002.0882;28706 \
    R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-9165389) 67108864, degreeTerms% "05192 1;05\
    195 -1;17941 -1;18149 -1;18446 -1;18882 -1;21848 -1;21982 -1;22538 -1;22605 -1;25632 -1;25\
    694 -1;25861 -1;25917 -1;26026 -1;26060 -1;26770 -1;26836 -1;25964 -1;26506 -1;26078 -1;26\
    616 -1;28098 -1;28132 -1;28187 -1;28253 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28\
    772 -1;28838 -1;28916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05195 R002.0854;17941 R002.0911;18149 R002.0859;18446 R002.0889;18882 R002.0860;21848 R002.090\
    4;21982 R002.0861;22538 R002.0929;22605 R002.0862;25632 R002.0927;25694 R002.0867;25861 R002.0\
    920;25917 R002.0868;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;25964 R002\
    .0913;26506 R002.0875;26078 R002.0897;26616 R002.0876;28098 R002.0908;28132 R002.0877;28187 R0\
    02.0898;28253 R002.0878;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 \
    R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (1490995) 33554432, degreeTerms% "05192 1;05194 -\
    1;18009 -1;18249 -1;22075 -1;22223 -1;18960 -1;19097 -1;22707 -1;22808 -1;25632 -1;25694 -1;25\
    861 -1;25917 -1;26026 -1;26060 -1;26770 -1;26836 -1;27417 -1;27443 -1;28279 -1;28310 -1;27507 \
    -1;27756 -1;28364 -1;28430 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28772 -1;28838 -1;2\
    8916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05194 R002.0854;18009 R002.0915;18249 R002.0863;22075 R002.0891;22223 R002.0864;18960 R002.090\
    5;19097 R002.0865;22707 R002.0892;22808 R002.0866;25632 R002.0927;25694 R002.0867;25861 R002.0\
    920;25917 R002.0868;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;27417 R002\
    .0922;27443 R002.0879;28279 R002.0935;28310 R002.0934;27507 R002.0909;27756 R002.0881;28364 R0\
    02.0900;28430 R002.0882;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 \
    R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (255825) 33554432, degreeTerms% "05192 1;05193 -\
    1;21792 -1;24153 -1;22160 -1;24221 -1;24515 -1;24753 -1;25755 -1;26438 -1;25964 -1;26506 -1;26\
    078 -1;26616 -1;28098 -1;28132 -1;28187 -1;28253 -1;27417 -1;27443 -1;28279 -1;28310 -1;27507 \
    -1;27756 -1;28364 -1;28430 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28772 -1;28838 -1;2\
    8916 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05193 R002.0854;21792 R002.0917;24153 R002.0871;22160 R002.0895;24221 R002.0872;24515 R002.090\
    7;24753 R002.0873;25755 R002.0896;26438 R002.0874;25964 R002.0913;26506 R002.0875;26078 R002.0\
    897;26616 R002.0876;28098 R002.0908;28132 R002.0877;28187 R002.0898;28253 R002.0878;27417 R002\
    .0922;27443 R002.0879;28279 R002.0935;28310 R002.0934;27507 R002.0909;27756 R002.0881;28364 R0\
    02.0900;28430 R002.0882;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 \
    R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-622603) 33554432, degreeTerms% "01920 1;01922 \
    -1;05205 -1;06331 -1;07187 -1;08786 -1;08586 -1;09139 -1;11972 -1;12074 -1;09598 -1;12585 -1;0\
    9979 -1;12733 -1;12775 -1;12993 -1;13084 -1;13352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01922 P002.0921;05205 P002.0956;06331 P002.0926;07187 P002.0940;08786 P002.0927;08586 P002.094\
    8;09139 P002.0928;11972 R002.0932;12074 P002.0929;09598 P002.0952;12585 P002.0954;09979 P002.0\
    944;12733 P002.0935;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-870879) 67108864, degreeTerms% "01920 1;01934 \
    -1;04528 -1;06331 -1;06146 -1;08786 -1;06308 -1;09139 -1;08770 -1;12074 -1;12310 -1;12585 -1;1\
    2366 -1;12733 -1;12539 -1;12993 -1;12640 -1;13352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01934 P002.0921;04528 P002.0922;06146 P002.0923;06308 P002.0924;08770 P002.0925;06331 P002.092\
    6;08786 P002.0927;09139 P002.0928;12074 P002.0929;12310 P002.0955;12366 P002.0931;12539 P003.0\
    963;12640 P002.0933;12585 P002.0954;12733 P002.0935;12993 P002.0936;13352 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (635279) 33554432, degreeTerms% "01920 1;01929 -\
    1;04805 -1;07187 -1;06146 -1;08786 -1;07124 -1;11972 -1;08770 -1;12074 -1;07236 -1;09979 -1;12\
    366 -1;12733 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01929 P002.0921;04805 P002.0938;06146 P002.0923;07124 R002.0933;08770 P002.0925;07187 P002.094\
    0;08786 P002.0927;11972 R002.0932;12074 P002.0929;07236 P002.0942;12366 P002.0931;09849 P002.0\
    943;12640 P002.0933;09979 P002.0944;12733 P002.0935;13084 P002.0945;13352 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3968919) 33554432, degreeTerms% "01920 1;0\
    1925 -1;05097 -1;08586 -1;06308 -1;09139 -1;07124 -1;11972 -1;08770 -1;12074 -1;09528 -1;1\
    2775 -1;12539 -1;12993 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01925 P002.0921;05097 P002.0947;06308 P002.0924;07124 R002.0933;08770 P002.0925;08586 P002.094\
    8;09139 P002.0928;11972 R002.0932;12074 P002.0929;09528 P003.0960;12539 P003.0963;09849 P002.0\
    943;12640 P002.0933;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (629081) 33554432, degreeTerms% "01920 1;01921 -\
    1;05983 -1;09598 -1;12310 -1;12585 -1;07236 -1;09979 -1;12366 -1;12733 -1;09528 -1;12775 -1;12\
    539 -1;12993 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01921 P002.0921;05983 P002.0951;12310 P002.0955;07236 P002.0942;12366 P002.0931;09528 P003.096\
    0;12539 P003.0963;09849 P002.0943;12640 P002.0933;09598 P002.0952;12585 P002.0954;09979 P002.0\
    944;12733 P002.0935;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05200


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1154409) 33554432, degreeTerms% "05199 1;05\
    205 -1;16302 -1;16967 -1;17054 -1;18553 -1;18150 -1;18883 -1;21983 -1;22607 -1;18247 -1;22\
    218 -1;19094 -1;22802 -1;25689 -1;25918 -1;26059 -1;26837 -1;24157 -1;24224 -1;24751 -1;26\
    442 -1;26513 -1;26623 -1;28133 -1;28254 -1;27442 -1;28311 -1;27755 -1;28431 -1;28531 -1;28\
    652 -1;28773 -1;28917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05205 R002.0854;16302 R002.0855;16967 R002.0856;17054 R002.0857;18553 R002.0858;18150 R002.085\
    9;18883 R002.0860;21983 R002.0861;22607 R002.0862;18247 R002.0863;22218 R002.0864;19094 R002.0\
    865;22802 R002.0866;25689 R002.0867;25918 R002.0868;26059 R002.0869;26837 R002.0870;24157 R002\
    .0871;24224 R002.0872;24751 R002.0873;26442 R002.0874;26513 R002.0875;26623 R002.0876;28133 R0\
    02.0877;28254 R002.0878;27442 R002.0879;28311 R002.0880;27755 R002.0881;28431 R002.0882;28531 \
    R002.0883;28652 R002.0884;28773 R002.0885;28917 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1848687) 67108864, degreeTerms% "05199 1;05\
    204 -1;16426 -1;16967 -1;18402 -1;18553 -1;18450 -1;18883 -1;22540 -1;22607 -1;22073 -1;22\
    218 -1;22704 -1;22802 -1;25863 -1;25918 -1;26771 -1;26837 -1;22165 -1;24224 -1;25760 -1;26\
    442 -1;26083 -1;26623 -1;28188 -1;28254 -1;28280 -1;28311 -1;28365 -1;28431 -1;28586 -1;28\
    652 -1;28839 -1;28917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05204 R002.0854;16426 R002.0887;16967 R002.0856;18402 R002.0928;18553 R002.0858;18450 R002.088\
    9;18883 R002.0860;22540 R002.0929;22607 R002.0862;22073 R002.0891;22218 R002.0864;22704 R002.0\
    892;22802 R002.0866;25863 R002.0920;25918 R002.0868;26771 R002.0894;26837 R002.0870;22165 R002\
    .0895;24224 R002.0872;25760 R002.0896;26442 R002.0874;26083 R002.0897;26623 R002.0876;28188 R0\
    02.0898;28254 R002.0878;28280 R002.0899;28311 R002.0880;28365 R002.0900;28431 R002.0882;28586 \
    R002.0901;28652 R002.0884;28839 R002.0902;28917 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1007557) 67108864, degreeTerms% "05199 1;05203 -\
    1;16711 -1;17054 -1;18402 -1;18553 -1;21849 -1;21983 -1;22540 -1;22607 -1;18959 -1;19094 -1;22\
    704 -1;22802 -1;26020 -1;26059 -1;26771 -1;26837 -1;24505 -1;24751 -1;25760 -1;26442 -1;28099 \
    -1;28133 -1;28188 -1;28254 -1;27493 -1;27755 -1;28365 -1;28431 -1;28707 -1;28773 -1;28839 -1;2\
    8917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05203 R002.0854;16711 R002.0903;17054 R002.0857;18402 R002.0928;18553 R002.0858;21849 R002.090\
    4;21983 R002.0861;22540 R002.0929;22607 R002.0862;18959 R002.0905;19094 R002.0865;22704 R002.0\
    892;22802 R002.0866;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;24505 R002\
    .0907;24751 R002.0873;25760 R002.0896;26442 R002.0874;28099 R002.0908;28133 R002.0877;28188 R0\
    02.0898;28254 R002.0878;27493 R002.0909;27755 R002.0881;28365 R002.0900;28431 R002.0882;28707 \
    R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-233671) 8388608, degreeTerms% "05199 1;0520\
    2 -1;17934 -1;18150 -1;18450 -1;18883 -1;21849 -1;21983 -1;22540 -1;22607 -1;25634 -1;2568\
    9 -1;25863 -1;25918 -1;26020 -1;26059 -1;26771 -1;26837 -1;25967 -1;26513 -1;26083 -1;2662\
    3 -1;28099 -1;28133 -1;28188 -1;28254 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;2877\
    3 -1;28839 -1;28917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05202 R002.0854;17934 R002.0930;18150 R002.0859;18450 R002.0889;18883 R002.0860;21849 R002.090\
    4;21983 R002.0861;22540 R002.0929;22607 R002.0862;25634 R002.0927;25689 R002.0867;25863 R002.0\
    920;25918 R002.0868;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;25967 R002\
    .0931;26513 R002.0875;26083 R002.0897;26623 R002.0876;28099 R002.0908;28133 R002.0877;28188 R0\
    02.0898;28254 R002.0878;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 \
    R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (347235) 16777216, degreeTerms% "05199 1;0520\
    1 -1;18012 -1;18247 -1;22073 -1;22218 -1;18959 -1;19094 -1;22704 -1;22802 -1;25634 -1;2568\
    9 -1;25863 -1;25918 -1;26020 -1;26059 -1;26771 -1;26837 -1;27413 -1;27442 -1;28280 -1;2831\
    1 -1;27493 -1;27755 -1;28365 -1;28431 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;2877\
    3 -1;28839 -1;28917 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05201 R002.0854;18012 R002.0915;18247 R002.0863;22073 R002.0891;22218 R002.0864;18959 R002.090\
    5;19094 R002.0865;22704 R002.0892;22802 R002.0866;25634 R002.0927;25689 R002.0867;25863 R002.0\
    920;25918 R002.0868;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;27413 R002\
    .0922;27442 R002.0879;28280 R002.0899;28311 R002.0880;27493 R002.0909;27755 R002.0881;28365 R0\
    02.0900;28431 R002.0882;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 \
    R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (2477) 1048576, degreeTerms% "05199 1;05200 -1;21\
    796 -1;24157 -1;22165 -1;24224 -1;24505 -1;24751 -1;25760 -1;26442 -1;25967 -1;26513 -1;26083 \
    -1;26623 -1;28099 -1;28133 -1;28188 -1;28254 -1;27413 -1;27442 -1;28280 -1;28311 -1;27493 -1;2\
    7755 -1;28365 -1;28431 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;28773 -1;28839 -1;2891\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05200 R002.0854;21796 R002.0917;24157 R002.0871;22165 R002.0895;24224 R002.0872;24505 R002.090\
    7;24751 R002.0873;25760 R002.0896;26442 R002.0874;25967 R002.0931;26513 R002.0875;26083 R002.0\
    897;26623 R002.0876;28099 R002.0908;28133 R002.0877;28188 R002.0898;28254 R002.0878;27413 R002\
    .0922;27442 R002.0879;28280 R002.0899;28311 R002.0880;27493 R002.0909;27755 R002.0881;28365 R0\
    02.0900;28431 R002.0882;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 \
    R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1270765) 67108864, degreeTerms% "00075 1;00076 \
    -1;00462 -1;00601 -1;00588 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00076 P001.0443;00462 P001.0483;00588 P001.0482;00601 P001.0479;00684 P001.0602"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-447331) 16777216, degreeTerms% "00075 1;00079 -\
    1;00292 -1;00601 -1;00531 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00079 P001.0443;00292 P001.0477;00531 P001.0604;00601 P001.0479;00684 P001.0602"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, degreeTerms% "00075 1;00085 \
    -1;00282 -1;00588 -1;00531 -1;00684 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00085 P001.0443;00282 P001.0481;00531 P001.0604;00588 P001.0482;00684 P001.0602"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-166289) 33554432, degreeTerms% "00274 1;00277 -\
    1;01173 -1;02729 -1;01531 -1;02931 -1;02035 -1;03093 -1;02280 -1;03339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00277 P001.0481;01173 P001.0535;01531 P001.0525;02035 P001.0532;02280 P002.0685;02729 P001.053\
    6;02931 P001.0529;03093 P001.0534;03339 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-7503) 2097152, degreeTerms% "00274 1;00275 -1;\
    01971 -1;02729 -1;02424 -1;02931 -1;02556 -1;03093 -1;02789 -1;03339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00275 P001.0481;01971 P001.0537;02424 P003.0965;02556 P001.0573;02789 P001.0528;02729 P001.053\
    6;02931 P001.0529;03093 P001.0534;03339 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-62035) 2097152, degreeTerms% "00274 1;0029\
    3 -1;00881 -1;01531 -1;02424 -1;02931 -1;01450 -1;02280 -1;02789 -1;03339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00293 P001.0481;00881 P001.0566;01450 P002.0684;01531 P001.0525;02280 P002.0685;02424 P003.096\
    5;02789 P001.0528;02931 P001.0529;03339 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-505217) 67108864, degreeTerms% "00274 1;00283 \
    -1;01112 -1;02035 -1;02556 -1;03093 -1;01450 -1;02280 -1;02789 -1;03339 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00283 P001.0481;01112 P001.0572;01450 P002.0684;02035 P001.0532;02280 P002.0685;02556 P001.057\
    3;02789 P001.0528;03093 P001.0534;03339 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-610889) 33554432, degreeTerms% "01957 1;01959 \
    -1;05212 -1;06401 -1;07160 -1;08870 -1;08620 -1;09158 -1;11984 -1;12103 -1;09579 -1;12571 -1;0\
    9951 -1;12715 -1;12748 -1;13006 -1;13057 -1;13365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01959 P002.0921;05212 P002.0956;06401 P002.0926;07160 P002.0940;08870 P002.0927;08620 P002.094\
    8;09158 P002.0928;11984 R002.0932;12103 P002.0929;09579 P002.0952;12571 P002.0934;09951 P002.0\
    944;12715 P002.0935;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (775) 2097152, degreeTerms% "01957 1;01971 -1;04\
    540 -1;06401 -1;06165 -1;08870 -1;06336 -1;09158 -1;08805 -1;12103 -1;12287 -1;12571 -1;12336 \
    -1;12715 -1;12517 -1;13006 -1;12587 -1;13365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01971 P002.0921;04540 P002.0922;06165 P002.0923;06336 P002.0924;08805 P002.0925;06401 P002.092\
    6;08870 P002.0927;09158 P002.0928;12103 P002.0929;12287 P002.0955;12336 P002.0931;12517 P003.0\
    963;12587 P002.0933;12571 P002.0934;12715 P002.0935;13006 P002.0936;13365 P002.0937"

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
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (337181) 67108864, degreeTerms% "01957 1;01966 -\
    1;04785 -1;07160 -1;06165 -1;08870 -1;07098 -1;11984 -1;08805 -1;12103 -1;07217 -1;09951 -1;12\
    336 -1;12715 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01966 P002.0921;04785 P002.0938;06165 P002.0923;07098 R002.0933;08805 P002.0925;07160 P002.094\
    0;08870 P002.0927;11984 R002.0932;12103 P002.0929;07217 P002.0942;12336 P002.0931;09800 P002.0\
    943;12587 P002.0933;09951 P002.0944;12715 P002.0935;13057 P002.0945;13365 P002.0937"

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

end EN.Certificate.ReplayDegreeRows.Rows05200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05216


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-264235) 67108864, degreeTerms% "01957 1;01962 -\
    1;05069 -1;08620 -1;06336 -1;09158 -1;07098 -1;11984 -1;08805 -1;12103 -1;09509 -1;12748 -1;12\
    517 -1;13006 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01962 P002.0921;05069 P002.0947;06336 P002.0924;07098 R002.0933;08805 P002.0925;08620 P002.094\
    8;09158 P002.0928;11984 R002.0932;12103 P002.0929;09509 P002.0949;12517 P003.0963;09800 P002.0\
    943;12587 P002.0933;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (112977) 67108864, degreeTerms% "01957 1;0195\
    8 -1;06027 -1;09579 -1;12287 -1;12571 -1;07217 -1;09951 -1;12336 -1;12715 -1;09509 -1;1274\
    8 -1;12517 -1;13006 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01958 P002.0921;06027 P002.0951;12287 P002.0955;07217 P002.0942;12336 P002.0931;09509 P002.094\
    9;12517 P003.0963;09800 P002.0943;12587 P002.0933;09579 P002.0952;12571 P002.0934;09951 P002.0\
    944;12715 P002.0935;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-405629) 67108864, degreeTerms% "00450 1;00462 -\
    1;00989 -1;01667 -1;01663 -1;02394 -1;02494 -1;03065 -1;03056 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00462 P001.0481;00989 P001.0523;01663 P001.0524;01667 P001.0525;02394 P001.0526;02494 P001.052\
    7;03056 P001.0528;03065 P001.0570;03511 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-850171) 33554432, degreeTerms% "00450 1;00453 -\
    1;01177 -1;01667 -1;02208 -1;02394 -1;02732 -1;03065 -1;03265 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00453 P001.0481;01177 P001.0580;01667 P001.0525;02208 P001.0532;02394 P001.0526;02732 P001.058\
    1;03065 P001.0570;03265 P001.0534;03511 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-473491) 67108864, degreeTerms% "00450 1;00456 -\
    1;01168 -1;01663 -1;02208 -1;02394 -1;02718 -1;03056 -1;03265 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00456 P001.0481;01168 P001.0531;01663 P001.0524;02208 P001.0532;02394 P001.0526;02718 P001.053\
    3;03056 P001.0528;03265 P001.0534;03511 P001.0530"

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
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3059563) 67108864, degreeTerms% "00450 1;00451 \
    -1;02015 -1;02494 -1;02732 -1;03065 -1;02718 -1;03056 -1;03265 -1;03511 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00451 P001.0481;02015 P001.0537;02494 P001.0527;02718 P001.0533;03056 P001.0528;02732 P001.058\
    1;03065 P001.0570;03265 P001.0534;03511 P001.0530"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-296701) 67108864, degreeTerms% "01163 1;01173 -\
    1;04052 -1;05669 -1;04273 -1;06637 -1;05369 -1;08440 -1;05906 -1;09050 -1;06107 -1;09735 -1;06\
    509 -1;10248 -1;08713 -1;10707 -1;08971 -1;10892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01173 P002.0680;04052 P002.0681;04273 P002.0653;05369 P002.0669;05906 P002.0655;06107 P002.067\
    7;06509 P002.0657;08713 P002.0671;08971 P002.0659;05669 P002.0682;06637 P002.0661;08440 P002.0\
    673;09050 P002.0663;09735 P002.0679;10248 P002.0687;10707 P002.0675;10892 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (246275) 33554432, degreeTerms% "01163 1;0116\
    4 -1;05211 -1;05669 -1;06192 -1;06637 -1;08298 -1;08440 -1;08840 -1;09050 -1;09576 -1;0973\
    5 -1;09667 -1;10248 -1;10374 -1;10707 -1;10657 -1;10892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01164 P002.0680;05211 P002.0683;06192 R002.0853;05669 P002.0682;06637 P002.0661;08298 P002.067\
    2;08840 P002.0662;08440 P002.0673;09050 P002.0663;09576 P002.0678;09667 P002.0686;09735 P002.0\
    679;10248 P002.0687;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (105907) 67108864, degreeTerms% "01163 1;0117\
    8 -1;03999 -1;04273 -1;06192 -1;06637 -1;05263 -1;05906 -1;08840 -1;09050 -1;05582 -1;0650\
    9 -1;09667 -1;10248 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01178 P002.0680;03999 P005.1672;04273 P002.0653;05263 P002.0654;05906 P002.0655;05582 P002.065\
    6;06509 P002.0657;08393 P002.0658;08971 P002.0659;06192 R002.0853;06637 P002.0661;08840 P002.0\
    662;09050 P002.0663;09667 P002.0686;10248 P002.0687;10657 P002.0666;10892 P002.0667"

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
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-602755) 67108864, degreeTerms% "01163 1;01169 -\
    1;04905 -1;05369 -1;08298 -1;08440 -1;05263 -1;05906 -1;08840 -1;09050 -1;08228 -1;08713 -1;10\
    374 -1;10707 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01169 P002.0680;04905 P002.0688;05263 P002.0654;05369 P002.0669;05906 P002.0655;08228 P002.068\
    9;08393 P002.0658;08713 P002.0671;08971 P002.0659;08298 P002.0672;08840 P002.0662;08440 P002.0\
    673;09050 P002.0663;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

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
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-17905) 8388608, degreeTerms% "01163 1;0116\
    6 -1;05109 -1;06107 -1;09576 -1;09735 -1;05582 -1;06509 -1;09667 -1;10248 -1;08228 -1;0871\
    3 -1;10374 -1;10707 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01166 P002.0680;05109 P002.0676;05582 P002.0656;06107 P002.0677;06509 P002.0657;08228 P002.068\
    9;08393 P002.0658;08713 P002.0671;08971 P002.0659;09576 P002.0678;09667 P002.0686;09735 P002.0\
    679;10248 P002.0687;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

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
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-299295) 67108864, degreeTerms% "05206 1;05\
    212 -1;16303 -1;16968 -1;17052 -1;18556 -1;18152 -1;18884 -1;21985 -1;22610 -1;18246 -1;22\
    216 -1;19092 -1;22799 -1;25686 -1;25919 -1;26057 -1;26838 -1;24172 -1;24235 -1;24750 -1;26\
    457 -1;26541 -1;26651 -1;28134 -1;28255 -1;27440 -1;28310 -1;27753 -1;28432 -1;28532 -1;28\
    653 -1;28774 -1;28918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05212 R002.0854;16303 R002.0855;16968 R002.0856;17052 R002.0857;18556 R002.0858;18152 R002.085\
    9;18884 R002.0860;21985 R002.0861;22610 R002.0862;18246 R002.0863;22216 R002.0864;19092 R002.0\
    865;22799 R002.0866;25686 R002.0867;25919 R002.0868;26057 R002.0869;26838 R002.0870;24172 R002\
    .0871;24235 R002.0872;24750 R002.0873;26457 R002.0874;26541 R002.0875;26651 R002.0876;28134 R0\
    02.0877;28255 R002.0878;27440 R002.0879;28310 R002.0880;27753 R002.0881;28432 R002.0882;28532 \
    R002.0883;28653 R002.0884;28774 R002.0885;28918 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-145637) 8388608, degreeTerms% "05206 1;05211 -\
    1;16436 -1;16968 -1;18404 -1;18556 -1;18464 -1;18884 -1;22543 -1;22610 -1;22072 -1;22216 -1;22\
    702 -1;22799 -1;25864 -1;25919 -1;26772 -1;26838 -1;22180 -1;24235 -1;25780 -1;26457 -1;26103 \
    -1;26651 -1;28189 -1;28255 -1;28279 -1;28310 -1;28366 -1;28432 -1;28587 -1;28653 -1;28840 -1;2\
    8918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05211 R002.0854;16436 R002.0887;16968 R002.0856;18404 R002.0928;18556 R002.0858;18464 R002.088\
    9;18884 R002.0860;22543 R002.0929;22610 R002.0862;22072 R002.0891;22216 R002.0864;22702 R002.0\
    892;22799 R002.0866;25864 R002.0920;25919 R002.0868;26772 R002.0894;26838 R002.0870;22180 R002\
    .0895;24235 R002.0872;25780 R002.0896;26457 R002.0874;26103 R002.0897;26651 R002.0876;28189 R0\
    02.0898;28255 R002.0878;28279 R002.0899;28310 R002.0880;28366 R002.0900;28432 R002.0882;28587 \
    R002.0901;28653 R002.0884;28840 R002.0902;28918 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (616691) 67108864, degreeTerms% "05206 1;05210 -\
    1;16707 -1;17052 -1;18404 -1;18556 -1;21852 -1;21985 -1;22543 -1;22610 -1;18958 -1;19092 -1;22\
    702 -1;22799 -1;26017 -1;26057 -1;26772 -1;26838 -1;24501 -1;24750 -1;25780 -1;26457 -1;28100 \
    -1;28134 -1;28189 -1;28255 -1;27489 -1;27753 -1;28366 -1;28432 -1;28708 -1;28774 -1;28840 -1;2\
    8918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05210 R002.0854;16707 R002.0903;17052 R002.0857;18404 R002.0928;18556 R002.0858;21852 R002.090\
    4;21985 R002.0861;22543 R002.0929;22610 R002.0862;18958 R002.0905;19092 R002.0865;22702 R002.0\
    892;22799 R002.0866;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;24501 R002\
    .0907;24750 R002.0873;25780 R002.0896;26457 R002.0874;28100 R002.0908;28134 R002.0877;28189 R0\
    02.0898;28255 R002.0878;27489 R002.0909;27753 R002.0881;28366 R002.0900;28432 R002.0882;28708 \
    R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-563665) 67108864, degreeTerms% "05206 1;05\
    209 -1;17929 -1;18152 -1;18464 -1;18884 -1;21852 -1;21985 -1;22543 -1;22610 -1;25637 -1;25\
    686 -1;25864 -1;25919 -1;26017 -1;26057 -1;26772 -1;26838 -1;25978 -1;26541 -1;26103 -1;26\
    651 -1;28100 -1;28134 -1;28189 -1;28255 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28\
    774 -1;28840 -1;28918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05209 R002.0854;17929 R002.0930;18152 R002.0859;18464 R002.0889;18884 R002.0860;21852 R002.090\
    4;21985 R002.0861;22543 R002.0929;22610 R002.0862;25637 R002.0912;25686 R002.0867;25864 R002.0\
    920;25919 R002.0868;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;25978 R002\
    .0931;26541 R002.0875;26103 R002.0897;26651 R002.0876;28100 R002.0908;28134 R002.0877;28189 R0\
    02.0898;28255 R002.0878;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 \
    R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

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
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-238543) 16777216, degreeTerms% "05206 1;05\
    208 -1;18018 -1;18246 -1;22072 -1;22216 -1;18958 -1;19092 -1;22702 -1;22799 -1;25637 -1;25\
    686 -1;25864 -1;25919 -1;26017 -1;26057 -1;26772 -1;26838 -1;27410 -1;27440 -1;28279 -1;28\
    310 -1;27489 -1;27753 -1;28366 -1;28432 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28\
    774 -1;28840 -1;28918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05208 R002.0854;18018 R002.0915;18246 R002.0863;22072 R002.0891;22216 R002.0864;18958 R002.090\
    5;19092 R002.0865;22702 R002.0892;22799 R002.0866;25637 R002.0912;25686 R002.0867;25864 R002.0\
    920;25919 R002.0868;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;27410 R002\
    .0922;27440 R002.0879;28279 R002.0899;28310 R002.0880;27489 R002.0909;27753 R002.0881;28366 R0\
    02.0900;28432 R002.0882;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 \
    R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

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

end EN.Certificate.ReplayDegreeRows.Rows05216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05232


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-913667) 67108864, degreeTerms% "05206 1;05207 -\
    1;21799 -1;24172 -1;22180 -1;24235 -1;24501 -1;24750 -1;25780 -1;26457 -1;25978 -1;26541 -1;26\
    103 -1;26651 -1;28100 -1;28134 -1;28189 -1;28255 -1;27410 -1;27440 -1;28279 -1;28310 -1;27489 \
    -1;27753 -1;28366 -1;28432 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28774 -1;28840 -1;2\
    8918 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05207 R002.0854;21799 R002.0921;24172 R002.0871;22180 R002.0895;24235 R002.0872;24501 R002.090\
    7;24750 R002.0873;25780 R002.0896;26457 R002.0874;25978 R002.0931;26541 R002.0875;26103 R002.0\
    897;26651 R002.0876;28100 R002.0908;28134 R002.0877;28189 R002.0898;28255 R002.0878;27410 R002\
    .0922;27440 R002.0879;28279 R002.0899;28310 R002.0880;27489 R002.0909;27753 R002.0881;28366 R0\
    02.0900;28432 R002.0882;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 \
    R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-3933949) 67108864, degreeTerms% "00598 1;00607 \
    -1;01538 -1;02804 -1;01788 -1;03353 -1;02941 -1;03534 -1;03476 -1;03715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00607 P001.0478;01538 P002.0776;01788 P002.0769;02804 P002.0817;03353 P002.0771;02941 P002.082\
    0;03476 P002.0773;03534 P002.0813;03715 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-3565535) 67108864, degreeTerms% "00598 1;00600 \
    -1;02047 -1;02804 -1;03029 -1;03353 -1;03107 -1;03534 -1;03611 -1;03715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00600 P001.0478;02047 P002.0780;02804 P002.0817;03029 P002.0770;03353 P002.0771;03107 P002.078\
    1;03534 P002.0813;03611 P002.0822;03715 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-156041) 4194304, degreeTerms% "00598 1;0060\
    3 -1;01670 -1;01788 -1;03029 -1;03353 -1;03066 -1;03476 -1;03611 -1;03715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00603 P001.0478;01670 P002.0768;01788 P002.0769;03029 P002.0770;03353 P002.0771;03066 P002.077\
    2;03476 P002.0773;03611 P002.0822;03715 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1672185) 33554432, degreeTerms% "00598 1;00599 \
    -1;02251 -1;02941 -1;03107 -1;03534 -1;03066 -1;03476 -1;03611 -1;03715 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00599 P001.0478;02251 P002.0814;02941 P002.0820;03066 P002.0772;03476 P002.0773;03107 P002.078\
    1;03534 P002.0813;03611 P002.0822;03715 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (1374109) 67108864, degreeTerms% "02038 1;02042 -\
    1;05219 -1;06408 -1;07502 -1;08913 -1;08661 -1;09182 -1;12023 -1;12141 -1;09861 -1;12649 -1;11\
    001 -1;13419 -1;13462 -1;13665 -1;13969 -1;14245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02042 P003.0966;05219 P003.0983;06408 P003.0968;07502 P003.0984;08913 P003.0970;08661 P003.098\
    5;09182 P003.0972;12023 P003.0986;12141 P003.0974;09861 P003.0987;12649 P003.0999;11001 P003.0\
    988;13419 P003.1000;13462 P003.0989;13665 P003.0980;13969 P003.0990;14245 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-102725) 16777216, degreeTerms% "02038 1;02047 -\
    1;04564 -1;06408 -1;06463 -1;08913 -1;06659 -1;09182 -1;09220 -1;12141 -1;12376 -1;12649 -1;12\
    674 -1;13419 -1;12877 -1;13665 -1;13724 -1;14245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02047 P003.0966;04564 P003.0967;06408 P003.0968;06463 P003.0969;08913 P003.0970;06659 P003.097\
    1;09182 P003.0972;09220 P003.0973;12141 P003.0974;12376 P003.0975;12649 P003.0999;12674 P003.0\
    977;13419 P003.1000;12877 P003.0979;13665 P003.0980;13724 P003.0981;14245 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-40671) 33554432, degreeTerms% "02038 1;0204\
    1 -1;05371 -1;07502 -1;06463 -1;08913 -1;08715 -1;12023 -1;09220 -1;12141 -1;09986 -1;1100\
    1 -1;12674 -1;13419 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02041 P003.0966;05371 P003.0991;06463 P003.0969;07502 P003.0984;08913 P003.0970;08715 P003.099\
    2;09220 P003.0973;12023 P003.0986;12141 P003.0974;09986 P003.0993;12674 P003.0977;11001 P003.0\
    988;13419 P003.1000;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-214905) 33554432, degreeTerms% "02038 1;02040 -\
    1;05825 -1;08661 -1;06659 -1;09182 -1;08715 -1;12023 -1;09220 -1;12141 -1;12749 -1;13462 -1;12\
    877 -1;13665 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02040 P003.0966;05825 P003.0995;06659 P003.0971;08661 P003.0985;09182 P003.0972;08715 P003.099\
    2;09220 P003.0973;12023 P003.0986;12141 P003.0974;12749 P003.0996;12877 P003.0979;13462 P003.0\
    989;13665 P003.0980;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-585953) 16777216, degreeTerms% "02038 1;02039 -\
    1;08621 -1;09861 -1;12376 -1;12649 -1;09986 -1;11001 -1;12674 -1;13419 -1;12749 -1;13462 -1;12\
    877 -1;13665 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02039 P003.0966;08621 P003.0997;12376 P003.0975;09861 P003.0987;12649 P003.0999;09986 P003.099\
    3;12674 P003.0977;11001 P003.0988;13419 P003.1000;12749 P003.0996;12877 P003.0979;13462 P003.0\
    989;13665 P003.0980;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-272405) 16777216, degreeTerms% "01526 1;01538 \
    -1;04153 -1;05691 -1;04397 -1;06859 -1;05743 -1;08482 -1;06912 -1;09405 -1;07358 -1;10114 -1;0\
    7983 -1;10796 -1;10140 -1;11343 -1;10827 -1;11683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01538 P002.0776;04153 P002.0782;04397 P002.0783;05691 P002.0823;06859 P002.0785;05743 P002.082\
    4;06912 P002.0787;08482 P002.0815;09405 P002.0789;07358 P002.0790;07983 P002.0791;10114 P002.0\
    792;10796 P002.0793;10140 P002.0825;10827 P002.0826;11343 P002.0796;11683 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-223673) 67108864, degreeTerms% "01526 1;01529 \
    -1;05218 -1;05691 -1;06463 -1;06859 -1;08342 -1;08482 -1;09220 -1;09405 -1;09858 -1;10114 -1;1\
    0477 -1;10796 -1;11118 -1;11343 -1;11528 -1;11683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01529 P002.0776;05218 P002.0807;05691 P002.0823;06463 P002.0799;06859 P002.0785;08342 P002.080\
    8;08482 P002.0815;09220 P002.0801;09405 P002.0789;09858 P002.0809;10114 P002.0792;10477 P002.0\
    803;10796 P002.0793;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (149939) 16777216, degreeTerms% "01526 1;01533 -\
    1;04276 -1;04397 -1;06463 -1;06859 -1;06510 -1;06912 -1;09220 -1;09405 -1;07680 -1;07983 -1;10\
    477 -1;10796 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01533 P002.0776;04276 P002.0798;04397 P002.0783;06463 P002.0799;06859 P002.0785;06510 P002.080\
    0;06912 P002.0787;09220 P002.0801;09405 P002.0789;07680 P002.0802;07983 P002.0791;10477 P002.0\
    803;10796 P002.0793;10580 P002.0804;10827 P002.0826;11528 P002.0805;11683 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-554751) 67108864, degreeTerms% "01526 1;01528 \
    -1;05307 -1;05743 -1;08342 -1;08482 -1;06510 -1;06912 -1;09220 -1;09405 -1;09947 -1;10140 -1;1\
    1118 -1;11343 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01528 P002.0776;05307 P002.0816;05743 P002.0824;06510 P002.0800;06912 P002.0787;08342 P002.080\
    8;08482 P002.0815;09220 P002.0801;09405 P002.0789;09947 P002.0812;10140 P002.0825;10580 P002.0\
    804;10827 P002.0826;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (664409) 67108864, degreeTerms% "01526 1;01527 -\
    1;07157 -1;07358 -1;09858 -1;10114 -1;07680 -1;07983 -1;10477 -1;10796 -1;09947 -1;10140 -1;11\
    118 -1;11343 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01527 P002.0776;07157 P002.0811;07358 P002.0790;07680 P002.0802;07983 P002.0791;09858 P002.080\
    9;10114 P002.0792;10477 P002.0803;10796 P002.0793;09947 P002.0812;10140 P002.0825;10580 P002.0\
    804;10827 P002.0826;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-162221) 33554432, degreeTerms% "05213 1;05\
    219 -1;16304 -1;16969 -1;17087 -1;18557 -1;18155 -1;18886 -1;21989 -1;22612 -1;18307 -1;22\
    281 -1;19232 -1;22851 -1;25695 -1;25920 -1;26237 -1;26917 -1;24175 -1;24237 -1;24811 -1;26\
    459 -1;26542 -1;26652 -1;28201 -1;28965 -1;27574 -1;28388 -1;27889 -1;29057 -1;29175 -1;29\
    319 -1;29463 -1;29632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05219 R002.0936;16304 R002.0937;16969 R002.0938;17087 R002.0939;18557 R002.0940;18155 R002.094\
    1;18886 R002.0942;21989 R002.0943;22612 R002.0944;18307 R002.0945;22281 R002.0946;19232 R002.0\
    947;22851 R002.0948;25695 R002.0949;25920 R002.0950;26237 R002.0951;26917 R002.0952;24175 R002\
    .0953;24237 R002.0954;24811 R002.0955;26459 R002.0956;26542 R002.0957;26652 R002.0958;28201 R0\
    02.0959;28965 R003.0960;27574 R003.0961;28388 R003.0962;27889 R003.0963;29057 R003.0964;29175 \
    R003.0965;29319 R003.0966;29463 R003.0967;29632 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05232
end
end

/- ENReplay.Batches.Degree.B0082 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05248


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-410561) 67108864, degreeTerms% "05213 1;05218 -\
    1;16437 -1;16969 -1;18406 -1;18557 -1;18467 -1;18886 -1;22547 -1;22612 -1;22116 -1;22281 -1;22\
    764 -1;22851 -1;25865 -1;25920 -1;26839 -1;26917 -1;22226 -1;24237 -1;25783 -1;26459 -1;26106 \
    -1;26652 -1;28919 -1;28965 -1;28322 -1;28388 -1;29014 -1;29057 -1;29241 -1;29319 -1;29541 -1;2\
    9632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05218 R002.0936;16437 R003.0969;16969 R002.0938;18406 R003.0970;18557 R002.0940;18467 R003.097\
    1;18886 R002.0942;22547 R003.0972;22612 R002.0944;22116 R003.0973;22281 R002.0946;22764 R003.0\
    974;22851 R002.0948;25865 R003.0975;25920 R002.0950;26839 R003.0976;26917 R002.0952;22226 R003\
    .0977;24237 R002.0954;25783 R003.0978;26459 R002.0956;26106 R003.0979;26652 R002.0958;28919 R0\
    03.0980;28965 R003.0960;28322 R003.0981;28388 R003.0962;29014 R003.0982;29057 R003.0964;29241 \
    R003.0983;29319 R003.0966;29541 R003.0984;29632 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (589231) 67108864, degreeTerms% "05213 1;0521\
    7 -1;16880 -1;17087 -1;18406 -1;18557 -1;21858 -1;21989 -1;22547 -1;22612 -1;19062 -1;1923\
    2 -1;22764 -1;22851 -1;26171 -1;26237 -1;26839 -1;26917 -1;24654 -1;24811 -1;25783 -1;2645\
    9 -1;28135 -1;28201 -1;28919 -1;28965 -1;27823 -1;27889 -1;29014 -1;29057 -1;29385 -1;2946\
    3 -1;29541 -1;29632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05217 R002.0936;16880 R003.0985;17087 R002.0939;18406 R003.0970;18557 R002.0940;21858 R003.098\
    6;21989 R002.0943;22547 R003.0972;22612 R002.0944;19062 R003.0987;19232 R002.0947;22764 R003.0\
    974;22851 R002.0948;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;24654 R003\
    .0989;24811 R002.0955;25783 R003.0978;26459 R002.0956;28135 R003.0990;28201 R002.0959;28919 R0\
    03.0980;28965 R003.0960;27823 R003.0991;27889 R003.0963;29014 R003.0982;29057 R003.0964;29385 \
    R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-193229) 67108864, degreeTerms% "05213 1;05216 -\
    1;17942 -1;18155 -1;18467 -1;18886 -1;21858 -1;21989 -1;22547 -1;22612 -1;25668 -1;25695 -1;25\
    865 -1;25920 -1;26171 -1;26237 -1;26839 -1;26917 -1;25982 -1;26542 -1;26106 -1;26652 -1;28135 \
    -1;28201 -1;28919 -1;28965 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;29463 -1;29541 -1;2\
    9632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05216 R002.0936;17942 R003.0993;18155 R002.0941;18467 R003.0971;18886 R002.0942;21858 R003.098\
    6;21989 R002.0943;22547 R003.0972;22612 R002.0944;25668 R003.0994;25695 R002.0949;25865 R003.0\
    975;25920 R002.0950;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;25982 R003\
    .0995;26542 R002.0957;26106 R003.0979;26652 R002.0958;28135 R003.0990;28201 R002.0959;28919 R0\
    03.0980;28965 R003.0960;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 \
    R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (937525) 67108864, degreeTerms% "05213 1;0521\
    5 -1;18127 -1;18307 -1;22116 -1;22281 -1;19062 -1;19232 -1;22764 -1;22851 -1;25668 -1;2569\
    5 -1;25865 -1;25920 -1;26171 -1;26237 -1;26839 -1;26917 -1;27519 -1;27574 -1;28322 -1;2838\
    8 -1;27823 -1;27889 -1;29014 -1;29057 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;2946\
    3 -1;29541 -1;29632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05215 R002.0936;18127 R003.0997;18307 R002.0945;22116 R003.0973;22281 R002.0946;19062 R003.098\
    7;19232 R002.0947;22764 R003.0974;22851 R002.0948;25668 R003.0994;25695 R002.0949;25865 R003.0\
    975;25920 R002.0950;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;27519 R003\
    .0998;27574 R003.0961;28322 R003.0981;28388 R003.0962;27823 R003.0991;27889 R003.0963;29014 R0\
    03.0982;29057 R003.0964;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 \
    R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-531237) 67108864, degreeTerms% "05213 1;05214 -\
    1;21822 -1;24175 -1;22226 -1;24237 -1;24654 -1;24811 -1;25783 -1;26459 -1;25982 -1;26542 -1;26\
    106 -1;26652 -1;28135 -1;28201 -1;28919 -1;28965 -1;27519 -1;27574 -1;28322 -1;28388 -1;27823 \
    -1;27889 -1;29014 -1;29057 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;29463 -1;29541 -1;2\
    9632 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05214 R002.0936;21822 R003.0999;24175 R002.0953;22226 R003.0977;24237 R002.0954;24654 R003.098\
    9;24811 R002.0955;25783 R003.0978;26459 R002.0956;25982 R003.0995;26542 R002.0957;26106 R003.0\
    979;26652 R002.0958;28135 R003.0990;28201 R002.0959;28919 R003.0980;28965 R003.0960;27519 R003\
    .0998;27574 R003.0961;28322 R003.0981;28388 R003.0962;27823 R003.0991;27889 R003.0963;29014 R0\
    03.0982;29057 R003.0964;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 \
    R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-444409) 67108864, degreeTerms% "00563 1;00572 -\
    1;01480 -1;02817 -1;01772 -1;03304 -1;02856 -1;03559 -1;03319 -1;03682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00572 P001.0478;01480 P002.0776;01772 P002.0769;02817 P002.0777;03304 P002.0771;02856 P002.077\
    8;03319 P002.0773;03559 P002.0779;03682 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-609255) 67108864, degreeTerms% "00563 1;00565 -\
    1;02105 -1;02817 -1;02874 -1;03304 -1;03215 -1;03559 -1;03573 -1;03682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00565 P001.0478;02105 P002.0780;02817 P002.0777;02874 P002.0770;03304 P002.0771;03215 P002.078\
    1;03559 P002.0779;03573 P002.0774;03682 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-552877) 67108864, degreeTerms% "00563 1;00568 -\
    1;01512 -1;01772 -1;02874 -1;03304 -1;02893 -1;03319 -1;03573 -1;03682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00568 P001.0478;01512 P002.0768;01772 P002.0769;02874 P002.0770;03304 P002.0771;02893 P002.077\
    2;03319 P002.0773;03573 P002.0774;03682 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1351573) 67108864, degreeTerms% "00563 1;00564 \
    -1;02230 -1;02856 -1;03215 -1;03559 -1;02893 -1;03319 -1;03573 -1;03682 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00564 P001.0478;02230 P002.0814;02856 P002.0778;02893 P002.0772;03319 P002.0773;03215 P002.078\
    1;03559 P002.0779;03573 P002.0774;03682 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (296113) 33554432, degreeTerms% "02096 1;0210\
    0 -1;05226 -1;06436 -1;07484 -1;08940 -1;08689 -1;09208 -1;12040 -1;12160 -1;09812 -1;1259\
    9 -1;10982 -1;13400 -1;13509 -1;13712 -1;13989 -1;14265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02100 P003.0966;05226 P003.0983;06436 P003.0968;07484 P003.0984;08940 P003.0970;08689 P003.098\
    5;09208 P003.0972;12040 P003.0986;12160 P003.0974;09812 P003.0987;12599 P003.0976;10982 P003.0\
    988;13400 P003.0978;13509 P003.0989;13712 P003.0980;13989 P003.0990;14265 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-457281) 67108864, degreeTerms% "02096 1;02105 \
    -1;04582 -1;06436 -1;06484 -1;08940 -1;06707 -1;09208 -1;09247 -1;12160 -1;12393 -1;12599 -1;1\
    2619 -1;13400 -1;12925 -1;13712 -1;13757 -1;14265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02105 P003.0966;04582 P003.0967;06436 P003.0968;06484 P003.0969;08940 P003.0970;06707 P003.097\
    1;09208 P003.0972;09247 P003.0973;12160 P003.0974;12393 P003.0975;12599 P003.0976;12619 P003.1\
    002;13400 P003.0978;12925 P003.0979;13712 P003.0980;13757 P003.0981;14265 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (997) 16777216, degreeTerms% "02096 1;02099 -1;0\
    5287 -1;07484 -1;06484 -1;08940 -1;08736 -1;12040 -1;09247 -1;12160 -1;09832 -1;10982 -1;1261\
    9 -1;13400 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02099 P003.0966;05287 P003.0991;06484 P003.0969;07484 P003.0984;08940 P003.0970;08736 P003.099\
    2;09247 P003.0973;12040 P003.0986;12160 P003.0974;09832 P003.0993;12619 P003.1002;10982 P003.0\
    988;13400 P003.0978;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-217363) 16777216, degreeTerms% "02096 1;02098 \
    -1;05861 -1;08689 -1;06707 -1;09208 -1;08736 -1;12040 -1;09247 -1;12160 -1;12792 -1;13509 -1;1\
    2925 -1;13712 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02098 P003.0966;05861 P003.0995;06707 P003.0971;08689 P003.0985;09208 P003.0972;08736 P003.099\
    2;09247 P003.0973;12040 P003.0986;12160 P003.0974;12792 P003.0996;12925 P003.0979;13509 P003.0\
    989;13712 P003.0980;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (145551) 67108864, degreeTerms% "02096 1;02097 -\
    1;08607 -1;09812 -1;12393 -1;12599 -1;09832 -1;10982 -1;12619 -1;13400 -1;12792 -1;13509 -1;12\
    925 -1;13712 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02097 P003.0966;08607 P003.0997;12393 P003.0975;09812 P003.0987;12599 P003.0976;09832 P003.099\
    3;12619 P003.1002;10982 P003.0988;13400 P003.0978;12792 P003.0996;12925 P003.0979;13509 P003.0\
    989;13712 P003.0980;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-143653) 67108864, degreeTerms% "01468 1;01480 \
    -1;04135 -1;05696 -1;04380 -1;06821 -1;05707 -1;08492 -1;06826 -1;09372 -1;07310 -1;10066 -1;0\
    7887 -1;10741 -1;10078 -1;11310 -1;10753 -1;11645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01480 P002.0776;04135 P002.0782;04380 P002.0783;05696 P002.0784;06821 P002.0785;05707 P002.078\
    6;06826 P002.0787;08492 P002.0788;09372 P002.0789;07310 P002.0790;07887 P002.0791;10066 P002.0\
    792;10741 P002.0793;10078 P002.0794;10753 P002.0795;11310 P002.0796;11645 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-228805) 33554432, degreeTerms% "01468 1;01471 \
    -1;05225 -1;05696 -1;06414 -1;06821 -1;08355 -1;08492 -1;09187 -1;09372 -1;09809 -1;10066 -1;1\
    0421 -1;10741 -1;11085 -1;11310 -1;11490 -1;11645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01471 P002.0776;05225 P002.0807;05696 P002.0784;06414 P002.0799;06821 P002.0785;08355 P002.080\
    8;08492 P002.0788;09187 P002.0801;09372 P002.0789;09809 P002.0809;10066 P002.0792;10421 P002.0\
    803;10741 P002.0793;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-842837) 67108864, degreeTerms% "01468 1;01475 -\
    1;04263 -1;04380 -1;06414 -1;06821 -1;06419 -1;06826 -1;09187 -1;09372 -1;07639 -1;07887 -1;10\
    421 -1;10741 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01475 P002.0776;04263 P002.0798;04380 P002.0783;06414 P002.0799;06821 P002.0785;06419 P002.080\
    0;06826 P002.0787;09187 P002.0801;09372 P002.0789;07639 P002.0802;07887 P002.0791;10421 P002.0\
    803;10741 P002.0793;10433 P002.0804;10753 P002.0795;11490 P002.0805;11645 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-516907) 33554432, degreeTerms% "01468 1;01470 -\
    1;05272 -1;05707 -1;08355 -1;08492 -1;06419 -1;06826 -1;09187 -1;09372 -1;09821 -1;10078 -1;11\
    085 -1;11310 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01470 P002.0776;05272 P002.0816;05707 P002.0786;06419 P002.0800;06826 P002.0787;08355 P002.080\
    8;08492 P002.0788;09187 P002.0801;09372 P002.0789;09821 P002.0812;10078 P002.0794;10433 P002.0\
    804;10753 P002.0795;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1071309) 67108864, degreeTerms% "01468 1;01469 \
    -1;07111 -1;07310 -1;09809 -1;10066 -1;07639 -1;07887 -1;10421 -1;10741 -1;09821 -1;10078 -1;1\
    1085 -1;11310 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01469 P002.0776;07111 P002.0811;07310 P002.0790;07639 P002.0802;07887 P002.0791;09809 P002.080\
    9;10066 P002.0792;10421 P002.0803;10741 P002.0793;09821 P002.0812;10078 P002.0794;10433 P002.0\
    804;10753 P002.0795;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-962099) 67108864, degreeTerms% "05220 1;05226 -\
    1;16305 -1;16970 -1;17081 -1;18558 -1;18157 -1;18888 -1;21990 -1;22613 -1;18299 -1;22272 -1;19\
    226 -1;22844 -1;25698 -1;25923 -1;26228 -1;26918 -1;24178 -1;24240 -1;24802 -1;26462 -1;26547 \
    -1;26658 -1;28202 -1;28966 -1;27566 -1;28379 -1;27880 -1;29047 -1;29176 -1;29320 -1;29464 -1;2\
    9633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05226 R002.0936;16305 R002.0937;16970 R002.0938;17081 R002.0939;18558 R002.0940;18157 R002.094\
    1;18888 R002.0942;21990 R002.0943;22613 R002.0944;18299 R002.0945;22272 R002.0946;19226 R002.0\
    947;22844 R002.0948;25698 R002.0949;25923 R002.0950;26228 R002.0951;26918 R002.0952;24178 R002\
    .0953;24240 R002.0954;24802 R002.0955;26462 R002.0956;26547 R002.0957;26658 R002.0958;28202 R0\
    02.0959;28966 R003.0960;27566 R003.0961;28379 R003.0962;27880 R003.0963;29047 R003.0964;29176 \
    R003.0965;29320 R003.0966;29464 R003.0967;29633 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-46555) 16777216, degreeTerms% "05220 1;0522\
    5 -1;16440 -1;16970 -1;18407 -1;18558 -1;18472 -1;18888 -1;22548 -1;22613 -1;22109 -1;2227\
    2 -1;22755 -1;22844 -1;25867 -1;25923 -1;26840 -1;26918 -1;22232 -1;24240 -1;25787 -1;2646\
    2 -1;26112 -1;26658 -1;28920 -1;28966 -1;28313 -1;28379 -1;29004 -1;29047 -1;29242 -1;2932\
    0 -1;29542 -1;29633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05225 R002.0936;16440 R003.0969;16970 R002.0938;18407 R003.0970;18558 R002.0940;18472 R003.097\
    1;18888 R002.0942;22548 R003.0972;22613 R002.0944;22109 R003.0973;22272 R002.0946;22755 R003.0\
    974;22844 R002.0948;25867 R003.0975;25923 R002.0950;26840 R003.0976;26918 R002.0952;22232 R003\
    .0977;24240 R002.0954;25787 R003.0978;26462 R002.0956;26112 R003.0979;26658 R002.0958;28920 R0\
    03.0980;28966 R003.0960;28313 R003.0981;28379 R003.0962;29004 R003.0982;29047 R003.0964;29242 \
    R003.0983;29320 R003.0966;29542 R003.0984;29633 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (525289) 33554432, degreeTerms% "05220 1;0522\
    4 -1;16876 -1;17081 -1;18407 -1;18558 -1;21859 -1;21990 -1;22548 -1;22613 -1;19054 -1;1922\
    6 -1;22755 -1;22844 -1;26162 -1;26228 -1;26840 -1;26918 -1;24649 -1;24802 -1;25787 -1;2646\
    2 -1;28136 -1;28202 -1;28920 -1;28966 -1;27814 -1;27880 -1;29004 -1;29047 -1;29386 -1;2946\
    4 -1;29542 -1;29633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05224 R002.0936;16876 R003.0985;17081 R002.0939;18407 R003.0970;18558 R002.0940;21859 R003.098\
    6;21990 R002.0943;22548 R003.0972;22613 R002.0944;19054 R003.0987;19226 R002.0947;22755 R003.0\
    974;22844 R002.0948;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;24649 R003\
    .0989;24802 R002.0955;25787 R003.0978;26462 R002.0956;28136 R003.0990;28202 R002.0959;28920 R0\
    03.0980;28966 R003.0960;27814 R003.0991;27880 R003.0963;29004 R003.0982;29047 R003.0964;29386 \
    R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (2101) 1048576, degreeTerms% "05220 1;05223 -1;17\
    944 -1;18157 -1;18472 -1;18888 -1;21859 -1;21990 -1;22548 -1;22613 -1;25670 -1;25698 -1;25867 \
    -1;25923 -1;26162 -1;26228 -1;26840 -1;26918 -1;25987 -1;26547 -1;26112 -1;26658 -1;28136 -1;2\
    8202 -1;28920 -1;28966 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;29464 -1;29542 -1;2963\
    3 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05223 R002.0936;17944 R003.0993;18157 R002.0941;18472 R003.0971;18888 R002.0942;21859 R003.098\
    6;21990 R002.0943;22548 R003.0972;22613 R002.0944;25670 R003.0994;25698 R002.0949;25867 R003.0\
    975;25923 R002.0950;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;25987 R003\
    .0995;26547 R002.0957;26112 R003.0979;26658 R002.0958;28136 R003.0990;28202 R002.0959;28920 R0\
    03.0980;28966 R003.0960;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 \
    R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-395257) 67108864, degreeTerms% "05220 1;05222 -\
    1;18120 -1;18299 -1;22109 -1;22272 -1;19054 -1;19226 -1;22755 -1;22844 -1;25670 -1;25698 -1;25\
    867 -1;25923 -1;26162 -1;26228 -1;26840 -1;26918 -1;27511 -1;27566 -1;28313 -1;28379 -1;27814 \
    -1;27880 -1;29004 -1;29047 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;29464 -1;29542 -1;2\
    9633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05222 R002.0936;18120 R003.0997;18299 R002.0945;22109 R003.0973;22272 R002.0946;19054 R003.098\
    7;19226 R002.0947;22755 R003.0974;22844 R002.0948;25670 R003.0994;25698 R002.0949;25867 R003.0\
    975;25923 R002.0950;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;27511 R003\
    .0998;27566 R003.0961;28313 R003.0981;28379 R003.0962;27814 R003.0991;27880 R003.0963;29004 R0\
    03.0982;29047 R003.0964;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 \
    R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-79411) 67108864, degreeTerms% "05220 1;0522\
    1 -1;21827 -1;24178 -1;22232 -1;24240 -1;24649 -1;24802 -1;25787 -1;26462 -1;25987 -1;2654\
    7 -1;26112 -1;26658 -1;28136 -1;28202 -1;28920 -1;28966 -1;27511 -1;27566 -1;28313 -1;2837\
    9 -1;27814 -1;27880 -1;29004 -1;29047 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;2946\
    4 -1;29542 -1;29633 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05221 R002.0936;21827 R003.0999;24178 R002.0953;22232 R003.0977;24240 R002.0954;24649 R003.098\
    9;24802 R002.0955;25787 R003.0978;26462 R002.0956;25987 R003.0995;26547 R002.0957;26112 R003.0\
    979;26658 R002.0958;28136 R003.0990;28202 R002.0959;28920 R003.0980;28966 R003.0960;27511 R003\
    .0998;27566 R003.0961;28313 R003.0981;28379 R003.0962;27814 R003.0991;27880 R003.0963;29004 R0\
    03.0982;29047 R003.0964;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 \
    R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-240173) 67108864, degreeTerms% "00624 1;00631 -\
    1;01554 -1;02838 -1;01804 -1;03390 -1;02836 -1;03546 -1;03388 -1;03727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00631 P001.0478;01554 P002.0776;01804 P002.0769;02836 P002.0817;03388 P002.0771;02838 P002.082\
    0;03390 P002.0773;03546 P002.0813;03727 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (13217) 16777216, degreeTerms% "00624 1;0062\
    5 -1;02126 -1;02838 -1;03047 -1;03390 -1;03160 -1;03546 -1;03624 -1;03727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00625 P001.0478;02126 P002.0814;02838 P002.0820;03047 P002.0772;03390 P002.0773;03160 P002.078\
    1;03546 P002.0813;03624 P002.0774;03727 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-751059) 16777216, degreeTerms% "00624 1;00628 \
    -1;01687 -1;01804 -1;03047 -1;03390 -1;03045 -1;03388 -1;03624 -1;03727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00628 P001.0478;01687 P002.0768;01804 P002.0769;03045 P002.0770;03388 P002.0771;03047 P002.077\
    2;03390 P002.0773;03624 P002.0774;03727 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-3353789) 67108864, degreeTerms% "00624 1;0062\
    6 -1;02119 -1;02836 -1;03160 -1;03546 -1;03045 -1;03388 -1;03624 -1;03727 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00626 P001.0478;02119 P002.0780;02836 P002.0817;03045 P002.0770;03388 P002.0771;03160 P002.078\
    1;03546 P002.0813;03624 P002.0774;03727 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (10403) 67108864, degreeTerms% "02117 1;0212\
    1 -1;05233 -1;06443 -1;07509 -1;08954 -1;08682 -1;09201 -1;12047 -1;12166 -1;09875 -1;1266\
    3 -1;11014 -1;13432 -1;13502 -1;13705 -1;13996 -1;14272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02121 P003.0966;05233 P003.0983;06443 P003.0968;07509 P003.0984;08954 P003.0970;08682 P003.098\
    5;09201 P003.0972;12047 P003.0986;12166 P003.0974;09875 P003.0987;12663 P003.0976;11014 P003.0\
    988;13432 P003.0978;13502 P003.0989;13705 P003.0980;13996 P003.0990;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-672549) 67108864, degreeTerms% "02117 1;02126 \
    -1;04588 -1;06443 -1;06505 -1;08954 -1;06686 -1;09201 -1;09261 -1;12166 -1;12399 -1;12663 -1;1\
    2706 -1;13432 -1;12911 -1;13705 -1;13764 -1;14272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02126 P003.0966;04588 P003.0967;06443 P003.0968;06505 P003.0969;08954 P003.0970;06686 P003.097\
    1;09201 P003.0972;09261 P003.0973;12166 P003.0974;12399 P003.0975;12663 P003.0976;12706 P003.0\
    977;13432 P003.0978;12911 P003.0979;13705 P003.0980;13764 P003.0981;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-816041) 67108864, degreeTerms% "02117 1;02120 \
    -1;05385 -1;07509 -1;06505 -1;08954 -1;08750 -1;12047 -1;09261 -1;12166 -1;09993 -1;11014 -1;1\
    2706 -1;13432 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02120 P003.0966;05385 P003.0991;06505 P003.0969;07509 P003.0984;08954 P003.0970;08750 P003.099\
    2;09261 P003.0973;12047 P003.0986;12166 P003.0974;09993 P003.0993;12706 P003.0977;11014 P003.0\
    988;13432 P003.0978;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (170045) 67108864, degreeTerms% "02117 1;0211\
    9 -1;05844 -1;08682 -1;06686 -1;09201 -1;08750 -1;12047 -1;09261 -1;12166 -1;12783 -1;1350\
    2 -1;12911 -1;13705 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02119 P003.0966;05844 P003.0995;06686 P003.0971;08682 P003.0985;09201 P003.0972;08750 P003.099\
    2;09261 P003.0973;12047 P003.0986;12166 P003.0974;12783 P003.1003;12911 P003.0979;13502 P003.0\
    989;13705 P003.0980;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-287185) 8388608, degreeTerms% "02117 1;0211\
    8 -1;08628 -1;09875 -1;12399 -1;12663 -1;09993 -1;11014 -1;12706 -1;13432 -1;12783 -1;1350\
    2 -1;12911 -1;13705 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02118 P003.0966;08628 P003.0997;12399 P003.0975;09875 P003.0987;12663 P003.0976;09993 P003.099\
    3;12706 P003.0977;11014 P003.0988;13432 P003.0978;12783 P003.1003;12911 P003.0979;13502 P003.0\
    989;13705 P003.0980;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2339555) 67108864, degreeTerms% "01544 1;01554 \
    -1;04158 -1;05703 -1;04403 -1;06872 -1;05701 -1;08487 -1;06870 -1;09410 -1;07363 -1;10120 -1;0\
    7989 -1;10802 -1;10119 -1;11349 -1;10801 -1;11689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01554 P002.0776;04158 P002.0782;04403 P002.0783;05701 P002.0823;06870 P002.0785;05703 P002.082\
    4;06872 P002.0787;08487 P002.0815;09410 P002.0789;07363 P002.0790;07989 P002.0791;10119 P002.0\
    827;10801 P002.0828;10120 P002.0825;10802 P002.0826;11349 P002.0796;11689 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-100761) 4194304, degreeTerms% "01544 1;0154\
    6 -1;05232 -1;05703 -1;06470 -1;06872 -1;08348 -1;08487 -1;09226 -1;09410 -1;09872 -1;1012\
    0 -1;10491 -1;10802 -1;11124 -1;11349 -1;11534 -1;11689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01546 P002.0776;05232 P002.0816;05703 P002.0824;06470 P002.0800;06872 P002.0787;08348 P002.080\
    8;08487 P002.0815;09226 P002.0801;09410 P002.0789;09872 P002.0812;10120 P002.0825;10491 P002.0\
    804;10802 P002.0826;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (423349) 67108864, degreeTerms% "01544 1;0155\
    0 -1;04282 -1;04403 -1;06470 -1;06872 -1;06468 -1;06870 -1;09226 -1;09410 -1;07686 -1;0798\
    9 -1;10491 -1;10802 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01550 P002.0776;04282 P002.0798;04403 P002.0783;06468 P002.0799;06870 P002.0785;06470 P002.080\
    0;06872 P002.0787;09226 P002.0801;09410 P002.0789;07686 P002.0802;07989 P002.0791;10489 P002.0\
    803;10801 P002.0828;10491 P002.0804;10802 P002.0826;11534 P002.0805;11689 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3116119) 67108864, degreeTerms% "01544 1;01547 \
    -1;05230 -1;05701 -1;08348 -1;08487 -1;06468 -1;06870 -1;09226 -1;09410 -1;09870 -1;10119 -1;1\
    1124 -1;11349 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01547 P002.0776;05230 P002.0807;05701 P002.0823;06468 P002.0799;06870 P002.0785;08348 P002.080\
    8;08487 P002.0815;09226 P002.0801;09410 P002.0789;09870 P002.0809;10119 P002.0827;10489 P002.0\
    803;10801 P002.0828;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-18239) 16777216, degreeTerms% "01544 1;0154\
    5 -1;07163 -1;07363 -1;09872 -1;10120 -1;07686 -1;07989 -1;10491 -1;10802 -1;09870 -1;1011\
    9 -1;11124 -1;11349 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01545 P002.0776;07163 P002.0811;07363 P002.0790;07686 P002.0802;07989 P002.0791;09870 P002.080\
    9;10119 P002.0827;10489 P002.0803;10801 P002.0828;09872 P002.0812;10120 P002.0825;10491 P002.0\
    804;10802 P002.0826;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (313717) 33554432, degreeTerms% "05227 1;0523\
    3 -1;16306 -1;16971 -1;17088 -1;18560 -1;18156 -1;18887 -1;21991 -1;22614 -1;18309 -1;2228\
    3 -1;19234 -1;22853 -1;25697 -1;25922 -1;26238 -1;26919 -1;24180 -1;24241 -1;24814 -1;2646\
    3 -1;26546 -1;26657 -1;28203 -1;28967 -1;27575 -1;28389 -1;27890 -1;29058 -1;29177 -1;2932\
    1 -1;29465 -1;29634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05233 R002.0936;16306 R002.0937;16971 R002.0938;17088 R002.0939;18560 R002.0940;18156 R002.094\
    1;18887 R002.0942;21991 R002.0943;22614 R002.0944;18309 R002.0945;22283 R002.0946;19234 R002.0\
    947;22853 R002.0948;25697 R002.0949;25922 R002.0950;26238 R002.0951;26919 R002.0952;24180 R002\
    .0953;24241 R003.1000;24814 R002.0955;26463 R003.1001;26546 R002.0957;26657 R002.0958;28203 R0\
    02.0959;28967 R003.0960;27575 R003.0961;28389 R003.0962;27890 R003.0963;29058 R003.0964;29177 \
    R003.0965;29321 R003.0966;29465 R003.0967;29634 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (432083) 67108864, degreeTerms% "05227 1;0523\
    2 -1;16441 -1;16971 -1;18408 -1;18560 -1;18471 -1;18887 -1;22549 -1;22614 -1;22117 -1;2228\
    3 -1;22765 -1;22853 -1;25866 -1;25922 -1;26841 -1;26919 -1;22233 -1;24241 -1;25789 -1;2646\
    3 -1;26110 -1;26657 -1;28921 -1;28967 -1;28323 -1;28389 -1;29015 -1;29058 -1;29243 -1;2932\
    1 -1;29543 -1;29634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05232 R002.0936;16441 R003.0969;16971 R002.0938;18408 R003.0970;18560 R002.0940;18471 R003.097\
    1;18887 R002.0942;22549 R003.0972;22614 R002.0944;22117 R003.0973;22283 R002.0946;22765 R003.0\
    974;22853 R002.0948;25866 R003.0975;25922 R002.0950;26841 R003.0976;26919 R002.0952;22233 R003\
    .0977;24241 R003.1000;25789 R003.0978;26463 R003.1001;26110 R003.0979;26657 R002.0958;28921 R0\
    03.0980;28967 R003.0960;28323 R003.0981;28389 R003.0962;29015 R003.0982;29058 R003.0964;29243 \
    R003.0983;29321 R003.0966;29543 R003.0984;29634 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1573639) 67108864, degreeTerms% "05227 1;05\
    231 -1;16881 -1;17088 -1;18408 -1;18560 -1;21860 -1;21991 -1;22549 -1;22614 -1;19063 -1;19\
    234 -1;22765 -1;22853 -1;26172 -1;26238 -1;26841 -1;26919 -1;24656 -1;24814 -1;25789 -1;26\
    463 -1;28137 -1;28203 -1;28921 -1;28967 -1;27824 -1;27890 -1;29015 -1;29058 -1;29387 -1;29\
    465 -1;29543 -1;29634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05231 R002.0936;16881 R003.0985;17088 R002.0939;18408 R003.0970;18560 R002.0940;21860 R003.098\
    6;21991 R002.0943;22549 R003.0972;22614 R002.0944;19063 R003.0987;19234 R002.0947;22765 R003.0\
    974;22853 R002.0948;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;24656 R003\
    .0989;24814 R002.0955;25789 R003.0978;26463 R003.1001;28137 R003.0990;28203 R002.0959;28921 R0\
    03.0980;28967 R003.0960;27824 R003.0991;27890 R003.0963;29015 R003.0982;29058 R003.0964;29387 \
    R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-427945) 33554432, degreeTerms% "05227 1;05\
    230 -1;17943 -1;18156 -1;18471 -1;18887 -1;21860 -1;21991 -1;22549 -1;22614 -1;25669 -1;25\
    697 -1;25866 -1;25922 -1;26172 -1;26238 -1;26841 -1;26919 -1;25985 -1;26546 -1;26110 -1;26\
    657 -1;28137 -1;28203 -1;28921 -1;28967 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29\
    465 -1;29543 -1;29634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05230 R002.0936;17943 R003.0993;18156 R002.0941;18471 R003.0971;18887 R002.0942;21860 R003.098\
    6;21991 R002.0943;22549 R003.0972;22614 R002.0944;25669 R003.0994;25697 R002.0949;25866 R003.0\
    975;25922 R002.0950;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;25985 R003\
    .0995;26546 R002.0957;26110 R003.0979;26657 R002.0958;28137 R003.0990;28203 R002.0959;28921 R0\
    03.0980;28967 R003.0960;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 \
    R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-76775) 16777216, degreeTerms% "05227 1;05229 -\
    1;18128 -1;18309 -1;22117 -1;22283 -1;19063 -1;19234 -1;22765 -1;22853 -1;25669 -1;25697 -1;25\
    866 -1;25922 -1;26172 -1;26238 -1;26841 -1;26919 -1;27520 -1;27575 -1;28323 -1;28389 -1;27824 \
    -1;27890 -1;29015 -1;29058 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29465 -1;29543 -1;2\
    9634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05229 R002.0936;18128 R003.0997;18309 R002.0945;22117 R003.0973;22283 R002.0946;19063 R003.098\
    7;19234 R002.0947;22765 R003.0974;22853 R002.0948;25669 R003.0994;25697 R002.0949;25866 R003.0\
    975;25922 R002.0950;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;27520 R003\
    .0998;27575 R003.0961;28323 R003.0981;28389 R003.0962;27824 R003.0991;27890 R003.0963;29015 R0\
    03.0982;29058 R003.0964;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 \
    R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-786251) 67108864, degreeTerms% "05227 1;05\
    228 -1;21828 -1;24180 -1;22233 -1;24241 -1;24656 -1;24814 -1;25789 -1;26463 -1;25985 -1;26\
    546 -1;26110 -1;26657 -1;28137 -1;28203 -1;28921 -1;28967 -1;27520 -1;27575 -1;28323 -1;28\
    389 -1;27824 -1;27890 -1;29015 -1;29058 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29\
    465 -1;29543 -1;29634 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05228 R002.0936;21828 R003.0999;24180 R002.0953;22233 R003.0977;24241 R003.1000;24656 R003.098\
    9;24814 R002.0955;25789 R003.0978;26463 R003.1001;25985 R003.0995;26546 R002.0957;26110 R003.0\
    979;26657 R002.0958;28137 R003.0990;28203 R002.0959;28921 R003.0980;28967 R003.0960;27520 R003\
    .0998;27575 R003.0961;28323 R003.0981;28389 R003.0962;27824 R003.0991;27890 R003.0963;29015 R0\
    03.0982;29058 R003.0964;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 \
    R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (101019) 8388608, degreeTerms% "01563 1;0157\
    5 -1;04165 -1;05717 -1;04409 -1;06879 -1;05755 -1;08498 -1;06918 -1;09416 -1;07338 -1;1012\
    0 -1;07957 -1;10802 -1;10146 -1;11356 -1;10833 -1;11696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01575 P002.0776;04165 P002.0782;04409 P002.0783;05717 P002.0823;06879 P002.0785;05755 P002.082\
    4;06918 P002.0787;08498 P002.0815;09416 P002.0789;07338 P002.0790;07957 P002.0791;10120 P002.0\
    792;10802 P002.0793;10146 P002.0794;10833 P002.0795;11356 P002.0796;11696 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1086247) 67108864, degreeTerms% "01563 1;0\
    1566 -1;05239 -1;05717 -1;06477 -1;06879 -1;08362 -1;08498 -1;09233 -1;09416 -1;09865 -1;1\
    0120 -1;10484 -1;10802 -1;11131 -1;11356 -1;11541 -1;11696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01566 P002.0776;05239 P002.0807;05717 P002.0823;06477 P002.0799;06879 P002.0785;08362 P002.080\
    8;08498 P002.0815;09233 P002.0801;09416 P002.0789;09865 P002.0809;10120 P002.0792;10484 P002.0\
    803;10802 P002.0793;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (721649) 67108864, degreeTerms% "01563 1;01570 -\
    1;04289 -1;04409 -1;06477 -1;06879 -1;06517 -1;06918 -1;09233 -1;09416 -1;07656 -1;07957 -1;10\
    484 -1;10802 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01570 P002.0776;04289 P002.0798;04409 P002.0783;06477 P002.0799;06879 P002.0785;06517 P002.080\
    0;06918 P002.0787;09233 P002.0801;09416 P002.0789;07656 P002.0802;07957 P002.0791;10484 P002.0\
    803;10802 P002.0793;10538 P002.0804;10833 P002.0795;11541 P002.0805;11696 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-3715121) 67108864, degreeTerms% "01563 1;01565 \
    -1;05314 -1;05755 -1;08362 -1;08498 -1;06517 -1;06918 -1;09233 -1;09416 -1;09912 -1;10146 -1;1\
    1131 -1;11356 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01565 P002.0776;05314 P002.0816;05755 P002.0824;06517 P002.0800;06918 P002.0787;08362 P002.080\
    8;08498 P002.0815;09233 P002.0801;09416 P002.0789;09912 P002.0812;10146 P002.0794;10538 P002.0\
    804;10833 P002.0795;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (37305) 67108864, degreeTerms% "01563 1;01564 -1;\
    07137 -1;07338 -1;09865 -1;10120 -1;07656 -1;07957 -1;10484 -1;10802 -1;09912 -1;10146 -1;1113\
    1 -1;11356 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01564 P002.0776;07137 P002.0811;07338 P002.0790;07656 P002.0802;07957 P002.0791;09865 P002.080\
    9;10120 P002.0792;10484 P002.0803;10802 P002.0793;09912 P002.0812;10146 P002.0794;10538 P002.0\
    804;10833 P002.0795;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-131777) 8388608, degreeTerms% "05234 1;0524\
    0 -1;16307 -1;16973 -1;17089 -1;18561 -1;18159 -1;18889 -1;21992 -1;22615 -1;18310 -1;2228\
    4 -1;19235 -1;22854 -1;25699 -1;25924 -1;26239 -1;26920 -1;24179 -1;24241 -1;24813 -1;2646\
    3 -1;26548 -1;26659 -1;28204 -1;28968 -1;27576 -1;28390 -1;27891 -1;29059 -1;29178 -1;2932\
    2 -1;29466 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05240 R002.0936;16307 R002.0937;16973 R002.0938;17089 R002.0939;18561 R002.0940;18159 R002.094\
    1;18889 R002.0942;21992 R002.0943;22615 R002.0944;18310 R002.0945;22284 R002.0946;19235 R002.0\
    947;22854 R002.0948;25699 R002.0949;25924 R002.0950;26239 R002.0951;26920 R002.0952;24179 R002\
    .0953;24241 R002.0954;24813 R002.0955;26463 R002.0956;26548 R002.0957;26659 R002.0958;28204 R0\
    02.0959;28968 R003.0960;27576 R003.0961;28390 R003.0962;27891 R003.0963;29059 R003.0964;29178 \
    R003.0965;29322 R003.0966;29466 R003.0967;29635 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (191837) 8388608, degreeTerms% "05234 1;0523\
    9 -1;16442 -1;16973 -1;18409 -1;18561 -1;18473 -1;18889 -1;22550 -1;22615 -1;22118 -1;2228\
    4 -1;22766 -1;22854 -1;25868 -1;25924 -1;26842 -1;26920 -1;22230 -1;24241 -1;25788 -1;2646\
    3 -1;26111 -1;26659 -1;28922 -1;28968 -1;28324 -1;28390 -1;29016 -1;29059 -1;29244 -1;2932\
    2 -1;29544 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05239 R002.0936;16442 R003.0969;16973 R002.0938;18409 R003.0970;18561 R002.0940;18473 R003.097\
    1;18889 R002.0942;22550 R003.0972;22615 R002.0944;22118 R003.0973;22284 R002.0946;22766 R003.0\
    974;22854 R002.0948;25868 R003.0975;25924 R002.0950;26842 R003.0976;26920 R002.0952;22230 R003\
    .0977;24241 R002.0954;25788 R003.0978;26463 R002.0956;26111 R003.0979;26659 R002.0958;28922 R0\
    03.0980;28968 R003.0960;28324 R003.0981;28390 R003.0962;29016 R003.0982;29059 R003.0964;29244 \
    R003.0983;29322 R003.0966;29544 R003.0984;29635 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3439775) 67108864, degreeTerms% "05234 1;05\
    238 -1;16882 -1;17089 -1;18409 -1;18561 -1;21861 -1;21992 -1;22550 -1;22615 -1;19064 -1;19\
    235 -1;22766 -1;22854 -1;26173 -1;26239 -1;26842 -1;26920 -1;24655 -1;24813 -1;25788 -1;26\
    463 -1;28138 -1;28204 -1;28922 -1;28968 -1;27825 -1;27891 -1;29016 -1;29059 -1;29388 -1;29\
    466 -1;29544 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05238 R002.0936;16882 R003.0985;17089 R002.0939;18409 R003.0970;18561 R002.0940;21861 R003.098\
    6;21992 R002.0943;22550 R003.0972;22615 R002.0944;19064 R003.0987;19235 R002.0947;22766 R003.0\
    974;22854 R002.0948;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;24655 R003\
    .0989;24813 R002.0955;25788 R003.0978;26463 R002.0956;28138 R003.0990;28204 R002.0959;28922 R0\
    03.0980;28968 R003.0960;27825 R003.0991;27891 R003.0963;29016 R003.0982;29059 R003.0964;29388 \
    R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "05234 1;0523\
    7 -1;17945 -1;18159 -1;18473 -1;18889 -1;21861 -1;21992 -1;22550 -1;22615 -1;25671 -1;2569\
    9 -1;25868 -1;25924 -1;26173 -1;26239 -1;26842 -1;26920 -1;25986 -1;26548 -1;26111 -1;2665\
    9 -1;28138 -1;28204 -1;28922 -1;28968 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;2946\
    6 -1;29544 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05237 R002.0936;17945 R003.0993;18159 R002.0941;18473 R003.0971;18889 R002.0942;21861 R003.098\
    6;21992 R002.0943;22550 R003.0972;22615 R002.0944;25671 R003.0994;25699 R002.0949;25868 R003.0\
    975;25924 R002.0950;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;25986 R003\
    .0995;26548 R002.0957;26111 R003.0979;26659 R002.0958;28138 R003.0990;28204 R002.0959;28922 R0\
    03.0980;28968 R003.0960;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 \
    R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (611517) 67108864, degreeTerms% "05234 1;0523\
    6 -1;18129 -1;18310 -1;22118 -1;22284 -1;19064 -1;19235 -1;22766 -1;22854 -1;25671 -1;2569\
    9 -1;25868 -1;25924 -1;26173 -1;26239 -1;26842 -1;26920 -1;27521 -1;27576 -1;28324 -1;2839\
    0 -1;27825 -1;27891 -1;29016 -1;29059 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;2946\
    6 -1;29544 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05236 R002.0936;18129 R003.0997;18310 R002.0945;22118 R003.0973;22284 R002.0946;19064 R003.098\
    7;19235 R002.0947;22766 R003.0974;22854 R002.0948;25671 R003.0994;25699 R002.0949;25868 R003.0\
    975;25924 R002.0950;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;27521 R003\
    .0998;27576 R003.0961;28324 R003.0981;28390 R003.0962;27825 R003.0991;27891 R003.0963;29016 R0\
    03.0982;29059 R003.0964;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 \
    R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (243875) 16777216, degreeTerms% "05234 1;0523\
    5 -1;21825 -1;24179 -1;22230 -1;24241 -1;24655 -1;24813 -1;25788 -1;26463 -1;25986 -1;2654\
    8 -1;26111 -1;26659 -1;28138 -1;28204 -1;28922 -1;28968 -1;27521 -1;27576 -1;28324 -1;2839\
    0 -1;27825 -1;27891 -1;29016 -1;29059 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;2946\
    6 -1;29544 -1;29635 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05235 R002.0936;21825 R003.0999;24179 R002.0953;22230 R003.0977;24241 R002.0954;24655 R003.098\
    9;24813 R002.0955;25788 R003.0978;26463 R002.0956;25986 R003.0995;26548 R002.0957;26111 R003.0\
    979;26659 R002.0958;28138 R003.0990;28204 R002.0959;28922 R003.0980;28968 R003.0960;27521 R003\
    .0998;27576 R003.0961;28324 R003.0981;28390 R003.0962;27825 R003.0991;27891 R003.0963;29016 R0\
    03.0982;29059 R003.0964;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 \
    R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-105193) 8388608, degreeTerms% "00647 1;0065\
    2 -1;01596 -1;02880 -1;01816 -1;03406 -1;03017 -1;03580 -1;03488 -1;03742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00652 P001.0478;01596 P002.0768;01816 P002.0769;02880 P002.0821;03406 P002.0771;03017 P002.082\
    9;03488 P002.0773;03580 P002.0822;03742 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4869863) 67108864, degreeTerms% "00647 1;00649 \
    -1;02063 -1;02880 -1;02874 -1;03406 -1;03123 -1;03580 -1;03573 -1;03742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00649 P001.0478;02063 P002.0780;02874 P002.0817;02880 P002.0821;03406 P002.0771;03123 P002.078\
    1;03573 P002.0813;03580 P002.0822;03742 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-2775693) 33554432, degreeTerms% "00647 1;0065\
    6 -1;01591 -1;01816 -1;02874 -1;03406 -1;03008 -1;03488 -1;03573 -1;03742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00656 P001.0478;01591 P002.0776;01816 P002.0769;02874 P002.0817;03406 P002.0771;03008 P002.082\
    0;03488 P002.0773;03573 P002.0813;03742 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2190635) 67108864, degreeTerms% "00647 1;0064\
    8 -1;02268 -1;03017 -1;03123 -1;03580 -1;03008 -1;03488 -1;03573 -1;03742 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00648 P001.0478;02268 P002.0814;03008 P002.0820;03017 P002.0829;03488 P002.0773;03123 P002.078\
    1;03573 P002.0813;03580 P002.0822;03742 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1195163) 67108864, degreeTerms% "02055 1;0\
    2058 -1;05247 -1;06415 -1;07514 -1;08919 -1;08668 -1;09189 -1;12028 -1;12147 -1;09882 -1;1\
    2654 -1;11020 -1;13423 -1;13469 -1;13672 -1;13975 -1;14251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02058 P003.0966;05247 P003.0991;06415 P003.0969;07514 P003.0984;08919 P003.0970;08668 P003.099\
    2;09189 P003.0973;12028 P003.0986;12147 P003.0974;09882 P003.0993;12654 P003.0977;11020 P003.0\
    988;13423 P003.1000;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-992427) 33554432, degreeTerms% "02055 1;02063 \
    -1;04569 -1;06415 -1;06414 -1;08919 -1;06665 -1;09189 -1;09187 -1;12147 -1;12381 -1;12654 -1;1\
    2653 -1;13423 -1;12883 -1;13672 -1;13670 -1;14251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02063 P003.0966;04569 P003.0967;06414 P003.0968;06415 P003.0969;08919 P003.0970;06665 P003.097\
    1;09187 P003.0972;09189 P003.0973;12147 P003.0974;12381 P003.0975;12653 P003.0999;12654 P003.0\
    977;13423 P003.1000;12883 P003.0979;13670 P003.0980;13672 P003.0981;14251 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3402747) 67108864, degreeTerms% "02055 1;0\
    2059 -1;05245 -1;07514 -1;06414 -1;08919 -1;08666 -1;12028 -1;09187 -1;12147 -1;09881 -1;1\
    1020 -1;12653 -1;13423 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02059 P003.0966;05245 P003.0983;06414 P003.0968;07514 P003.0984;08919 P003.0970;08666 P003.098\
    5;09187 P003.0972;12028 P003.0986;12147 P003.0974;09881 P003.0987;12653 P003.0999;11020 P003.0\
    988;13423 P003.1000;13467 P003.0989;13670 P003.0980;13975 P003.0990;14251 P003.0982"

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

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2490201) 67108864, degreeTerms% "02055 1;0\
    2057 -1;05831 -1;08668 -1;06665 -1;09189 -1;08666 -1;12028 -1;09187 -1;12147 -1;12755 -1;1\
    3469 -1;12883 -1;13672 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02057 P003.0966;05831 P003.0995;06665 P003.0971;08666 P003.0985;09187 P003.0972;08668 P003.099\
    2;09189 P003.0973;12028 P003.0986;12147 P003.0974;12755 P003.0996;12883 P003.0979;13467 P003.0\
    989;13670 P003.0980;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05296
end
end

/- ENReplay.Batches.Degree.B0083 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows05312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-269335) 8388608, degreeTerms% "02055 1;0205\
    6 -1;08634 -1;09882 -1;12381 -1;12654 -1;09881 -1;11020 -1;12653 -1;13423 -1;12755 -1;1346\
    9 -1;12883 -1;13672 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02056 P003.0966;08634 P003.0997;12381 P003.0975;09881 P003.0987;12653 P003.0999;09882 P003.099\
    3;12654 P003.0977;11020 P003.0988;13423 P003.1000;12755 P003.0996;12883 P003.0979;13467 P003.0\
    989;13670 P003.0980;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-190625) 16777216, degreeTerms% "01584 1;01596 -\
    1;04171 -1;05724 -1;04415 -1;06886 -1;05776 -1;08505 -1;06931 -1;09428 -1;07369 -1;10127 -1;08\
    003 -1;10814 -1;10173 -1;11384 -1;10867 -1;11721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01596 P002.0776;04171 P002.0782;04415 P002.0783;05724 P002.0823;06886 P002.0785;05776 P002.082\
    4;06931 P002.0787;08505 P002.0815;09428 P002.0789;07369 P002.0790;08003 P002.0791;10127 P002.0\
    792;10814 P002.0793;10173 P002.0825;10867 P002.0826;11384 P002.0796;11721 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-51667) 33554432, degreeTerms% "01584 1;0158\
    7 -1;05246 -1;05724 -1;06484 -1;06886 -1;08369 -1;08505 -1;09247 -1;09428 -1;09879 -1;1012\
    7 -1;10505 -1;10814 -1;11159 -1;11384 -1;11566 -1;11721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01587 P002.0776;05246 P002.0807;05724 P002.0823;06484 P002.0799;06886 P002.0785;08369 P002.080\
    8;08505 P002.0815;09247 P002.0801;09428 P002.0789;09879 P002.0809;10127 P002.0792;10505 P002.0\
    803;10814 P002.0793;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-589759) 67108864, degreeTerms% "01584 1;01591 -\
    1;04295 -1;04415 -1;06484 -1;06886 -1;06538 -1;06931 -1;09247 -1;09428 -1;07693 -1;08003 -1;10\
    505 -1;10814 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01591 P002.0776;04295 P002.0798;04415 P002.0783;06484 P002.0799;06886 P002.0785;06538 P002.080\
    0;06931 P002.0787;09247 P002.0801;09428 P002.0789;07693 P002.0802;08003 P002.0791;10505 P002.0\
    803;10814 P002.0793;10601 P002.0804;10867 P002.0826;11566 P002.0805;11721 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-284385) 16777216, degreeTerms% "01584 1;01586 -\
    1;05335 -1;05776 -1;08369 -1;08505 -1;06538 -1;06931 -1;09247 -1;09428 -1;09961 -1;10173 -1;11\
    159 -1;11384 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01586 P002.0776;05335 P002.0816;05776 P002.0824;06538 P002.0800;06931 P002.0787;08369 P002.080\
    8;08505 P002.0815;09247 P002.0801;09428 P002.0789;09961 P002.0812;10173 P002.0825;10601 P002.0\
    804;10867 P002.0826;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1236649) 67108864, degreeTerms% "01584 1;01585 \
    -1;07170 -1;07369 -1;09879 -1;10127 -1;07693 -1;08003 -1;10505 -1;10814 -1;09961 -1;10173 -1;1\
    1159 -1;11384 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01585 P002.0776;07170 P002.0811;07369 P002.0790;07693 P002.0802;08003 P002.0791;09879 P002.080\
    9;10127 P002.0792;10505 P002.0803;10814 P002.0793;09961 P002.0812;10173 P002.0825;10601 P002.0\
    804;10867 P002.0826;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-6307) 262144, degreeTerms% "05241 1;05247 -1;16\
    308 -1;16974 -1;17090 -1;18562 -1;18160 -1;18890 -1;21993 -1;22616 -1;18311 -1;22285 -1;19236 \
    -1;22855 -1;25700 -1;25926 -1;26243 -1;26925 -1;24176 -1;24238 -1;24815 -1;26460 -1;26543 -1;2\
    6654 -1;28208 -1;28973 -1;27579 -1;28394 -1;27895 -1;29063 -1;29179 -1;29323 -1;29467 -1;2963\
    6 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05247 R002.0936;16308 R002.0937;16974 R002.0938;17090 R002.0939;18562 R002.0940;18160 R002.094\
    1;18890 R002.0942;21993 R002.0943;22616 R002.0944;18311 R002.0945;22285 R002.0946;19236 R002.0\
    947;22855 R002.0948;25700 R002.0949;25926 R002.0950;26243 R002.0951;26925 R002.0952;24176 R002\
    .0953;24238 R002.0954;24815 R002.0955;26460 R002.0956;26543 R002.0957;26654 R002.0958;28208 R0\
    02.0959;28973 R003.0960;27579 R003.0961;28394 R003.0962;27895 R003.0963;29063 R003.0964;29179 \
    R003.0965;29323 R003.0966;29467 R003.0967;29636 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1075697) 67108864, degreeTerms% "05241 1;05\
    246 -1;16438 -1;16974 -1;18407 -1;18562 -1;18468 -1;18890 -1;22548 -1;22616 -1;22119 -1;22\
    285 -1;22767 -1;22855 -1;25870 -1;25926 -1;26847 -1;26925 -1;22227 -1;24238 -1;25784 -1;26\
    460 -1;26108 -1;26654 -1;28927 -1;28973 -1;28328 -1;28394 -1;29020 -1;29063 -1;29245 -1;29\
    323 -1;29545 -1;29636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05246 R002.0936;16438 R003.0969;16974 R002.0938;18407 R003.1002;18562 R002.0940;18468 R003.097\
    1;18890 R002.0942;22548 R003.1003;22616 R002.0944;22119 R003.0973;22285 R002.0946;22767 R003.0\
    974;22855 R002.0948;25870 R003.0975;25926 R002.0950;26847 R003.0976;26925 R002.0952;22227 R003\
    .0977;24238 R002.0954;25784 R003.0978;26460 R002.0956;26108 R003.0979;26654 R002.0958;28927 R0\
    03.0980;28973 R003.0960;28328 R003.0981;28394 R003.0962;29020 R003.0982;29063 R003.0964;29245 \
    R003.0983;29323 R003.0966;29545 R003.0984;29636 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-24081) 4194304, degreeTerms% "05241 1;0524\
    5 -1;16883 -1;17090 -1;18407 -1;18562 -1;21862 -1;21993 -1;22548 -1;22616 -1;19065 -1;1923\
    6 -1;22767 -1;22855 -1;26177 -1;26243 -1;26847 -1;26925 -1;24657 -1;24815 -1;25784 -1;2646\
    0 -1;28142 -1;28208 -1;28927 -1;28973 -1;27829 -1;27895 -1;29020 -1;29063 -1;29389 -1;2946\
    7 -1;29545 -1;29636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05245 R002.0936;16883 R003.0985;17090 R002.0939;18407 R003.1002;18562 R002.0940;21862 R003.098\
    6;21993 R002.0943;22548 R003.1003;22616 R002.0944;19065 R003.0987;19236 R002.0947;22767 R003.0\
    974;22855 R002.0948;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;24657 R003\
    .0989;24815 R002.0955;25784 R003.0978;26460 R002.0956;28142 R003.0990;28208 R002.0959;28927 R0\
    03.0980;28973 R003.0960;27829 R003.0991;27895 R003.0963;29020 R003.0982;29063 R003.0964;29389 \
    R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-317619) 67108864, degreeTerms% "05241 1;05244 -\
    1;17946 -1;18160 -1;18468 -1;18890 -1;21862 -1;21993 -1;22548 -1;22616 -1;25672 -1;25700 -1;25\
    870 -1;25926 -1;26177 -1;26243 -1;26847 -1;26925 -1;25983 -1;26543 -1;26108 -1;26654 -1;28142 \
    -1;28208 -1;28927 -1;28973 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;29467 -1;29545 -1;2\
    9636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05244 R002.0936;17946 R003.0993;18160 R002.0941;18468 R003.0971;18890 R002.0942;21862 R003.098\
    6;21993 R002.0943;22548 R003.1003;22616 R002.0944;25672 R003.0994;25700 R002.0949;25870 R003.0\
    975;25926 R002.0950;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;25983 R003\
    .0995;26543 R002.0957;26108 R003.0979;26654 R002.0958;28142 R003.0990;28208 R002.0959;28927 R0\
    03.0980;28973 R003.0960;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 \
    R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1072625) 16777216, degreeTerms% "05241 1;0\
    5243 -1;18132 -1;18311 -1;22119 -1;22285 -1;19065 -1;19236 -1;22767 -1;22855 -1;25672 -1;2\
    5700 -1;25870 -1;25926 -1;26177 -1;26243 -1;26847 -1;26925 -1;27524 -1;27579 -1;28328 -1;2\
    8394 -1;27829 -1;27895 -1;29020 -1;29063 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;2\
    9467 -1;29545 -1;29636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05243 R002.0936;18132 R003.0997;18311 R002.0945;22119 R003.0973;22285 R002.0946;19065 R003.098\
    7;19236 R002.0947;22767 R003.0974;22855 R002.0948;25672 R003.0994;25700 R002.0949;25870 R003.0\
    975;25926 R002.0950;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;27524 R003\
    .0998;27579 R003.0961;28328 R003.0981;28394 R003.0962;27829 R003.0991;27895 R003.0963;29020 R0\
    03.0982;29063 R003.0964;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 \
    R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1070643) 67108864, degreeTerms% "05241 1;0\
    5242 -1;21823 -1;24176 -1;22227 -1;24238 -1;24657 -1;24815 -1;25784 -1;26460 -1;25983 -1;2\
    6543 -1;26108 -1;26654 -1;28142 -1;28208 -1;28927 -1;28973 -1;27524 -1;27579 -1;28328 -1;2\
    8394 -1;27829 -1;27895 -1;29020 -1;29063 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;2\
    9467 -1;29545 -1;29636 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05242 R002.0936;21823 R003.0999;24176 R002.0953;22227 R003.0977;24238 R002.0954;24657 R003.098\
    9;24815 R002.0955;25784 R003.0978;26460 R002.0956;25983 R003.0995;26543 R002.0957;26108 R003.0\
    979;26654 R002.0958;28142 R003.0990;28208 R002.0959;28927 R003.0980;28973 R003.0960;27524 R003\
    .0998;27579 R003.0961;28328 R003.0981;28394 R003.0962;27829 R003.0991;27895 R003.0963;29020 R0\
    03.0982;29063 R003.0964;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 \
    R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (25449) 67108864, degreeTerms% "02075 1;0207\
    9 -1;05254 -1;06429 -1;07527 -1;08933 -1;08675 -1;09195 -1;12034 -1;12153 -1;09896 -1;1266\
    1 -1;11039 -1;13430 -1;13476 -1;13679 -1;13982 -1;14258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02079 P003.0966;05254 P003.0983;06429 P003.0968;07527 P003.0984;08933 P003.0970;08675 P003.098\
    5;09195 P003.0972;12034 P003.0986;12153 P003.0974;09896 P003.0987;12661 P003.0999;11039 P003.0\
    988;13430 P003.1000;13476 P003.0989;13679 P003.0980;13982 P003.0990;14258 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-228089) 67108864, degreeTerms% "02075 1;02084 \
    -1;04576 -1;06429 -1;06477 -1;08933 -1;06679 -1;09195 -1;09233 -1;12153 -1;12345 -1;12661 -1;1\
    2681 -1;13430 -1;12890 -1;13679 -1;13731 -1;14258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02084 P003.0966;04576 P003.0967;06429 P003.0968;06477 P003.0969;08933 P003.0970;06679 P003.097\
    1;09195 P003.0972;09233 P003.0973;12153 P003.0974;12345 P003.0975;12661 P003.0999;12681 P003.0\
    977;13430 P003.1000;12890 P003.0979;13679 P003.0980;13731 P003.0981;14258 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-34103) 16777216, degreeTerms% "02075 1;02078 -\
    1;05378 -1;07527 -1;06477 -1;08933 -1;08722 -1;12034 -1;09233 -1;12153 -1;10000 -1;11039 -1;12\
    681 -1;13430 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02078 P003.0966;05378 P003.0991;06477 P003.0969;07527 P003.0984;08933 P003.0970;08722 P003.099\
    2;09233 P003.0973;12034 P003.0986;12153 P003.0974;10000 P003.0993;12681 P003.0977;11039 P003.0\
    988;13430 P003.1000;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (191481) 67108864, degreeTerms% "02075 1;02077 -\
    1;05838 -1;08675 -1;06679 -1;09195 -1;08722 -1;12034 -1;09233 -1;12153 -1;12762 -1;13476 -1;12\
    890 -1;13679 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02077 P003.0966;05838 P003.0995;06679 P003.0971;08675 P003.0985;09195 P003.0972;08722 P003.099\
    2;09233 P003.0973;12034 P003.0986;12153 P003.0974;12762 P003.0996;12890 P003.0979;13476 P003.0\
    989;13679 P003.0980;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-466267) 16777216, degreeTerms% "02075 1;02076 -\
    1;08561 -1;09896 -1;12345 -1;12661 -1;10000 -1;11039 -1;12681 -1;13430 -1;12762 -1;13476 -1;12\
    890 -1;13679 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02076 P003.0966;08561 P003.0997;12345 P003.0975;09896 P003.0987;12661 P003.0999;10000 P003.099\
    3;12681 P003.0977;11039 P003.0988;13430 P003.1000;12762 P003.0996;12890 P003.0979;13476 P003.0\
    989;13679 P003.0980;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1629621) 33554432, degreeTerms% "05248 1;05\
    254 -1;16309 -1;16976 -1;17092 -1;18564 -1;18161 -1;18891 -1;21994 -1;22617 -1;18313 -1;22\
    288 -1;19239 -1;22859 -1;25701 -1;25927 -1;26245 -1;26926 -1;24177 -1;24239 -1;24818 -1;26\
    461 -1;26544 -1;26655 -1;28209 -1;28974 -1;27581 -1;28396 -1;27897 -1;29065 -1;29180 -1;29\
    324 -1;29468 -1;29637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05254 R002.0936;16309 R002.0937;16976 R002.0938;17092 R002.0939;18564 R002.0940;18161 R002.094\
    1;18891 R002.0942;21994 R002.0943;22617 R002.0944;18313 R002.0945;22288 R002.0946;19239 R002.0\
    947;22859 R002.0948;25701 R002.0949;25927 R002.0950;26245 R002.0951;26926 R002.0952;24177 R002\
    .0953;24239 R002.0954;24818 R002.0955;26461 R002.0956;26544 R002.0957;26655 R002.0958;28209 R0\
    02.0959;28974 R003.0960;27581 R003.0961;28396 R003.0962;27897 R003.0963;29065 R003.0964;29180 \
    R003.0965;29324 R003.0966;29468 R003.0967;29637 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (1520917) 67108864, degreeTerms% "05248 1;05253 -\
    1;16439 -1;16976 -1;18409 -1;18564 -1;18470 -1;18891 -1;22550 -1;22617 -1;22121 -1;22288 -1;22\
    771 -1;22859 -1;25871 -1;25927 -1;26848 -1;26926 -1;22229 -1;24239 -1;25786 -1;26461 -1;26109 \
    -1;26655 -1;28928 -1;28974 -1;28330 -1;28396 -1;29022 -1;29065 -1;29246 -1;29324 -1;29546 -1;2\
    9637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05253 R002.0936;16439 R003.0969;16976 R002.0938;18409 R003.1002;18564 R002.0940;18470 R003.097\
    1;18891 R002.0942;22550 R003.1003;22617 R002.0944;22121 R003.0973;22288 R002.0946;22771 R003.0\
    974;22859 R002.0948;25871 R003.0975;25927 R002.0950;26848 R003.0976;26926 R002.0952;22229 R003\
    .0977;24239 R002.0954;25786 R003.0978;26461 R002.0956;26109 R003.0979;26655 R002.0958;28928 R0\
    03.0980;28974 R003.0960;28330 R003.0981;28396 R003.0962;29022 R003.0982;29065 R003.0964;29246 \
    R003.0983;29324 R003.0966;29546 R003.0984;29637 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1228423) 33554432, degreeTerms% "05248 1;05\
    252 -1;16886 -1;17092 -1;18409 -1;18564 -1;21863 -1;21994 -1;22550 -1;22617 -1;19068 -1;19\
    239 -1;22771 -1;22859 -1;26179 -1;26245 -1;26848 -1;26926 -1;24660 -1;24818 -1;25786 -1;26\
    461 -1;28143 -1;28209 -1;28928 -1;28974 -1;27831 -1;27897 -1;29022 -1;29065 -1;29390 -1;29\
    468 -1;29546 -1;29637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05252 R002.0936;16886 R003.0985;17092 R002.0939;18409 R003.1002;18564 R002.0940;21863 R003.098\
    6;21994 R002.0943;22550 R003.1003;22617 R002.0944;19068 R003.0987;19239 R002.0947;22771 R003.0\
    974;22859 R002.0948;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;24660 R003\
    .0989;24818 R002.0955;25786 R003.0978;26461 R002.0956;28143 R003.0990;28209 R002.0959;28928 R0\
    03.0980;28974 R003.0960;27831 R003.0991;27897 R003.0963;29022 R003.0982;29065 R003.0964;29390 \
    R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1090339) 33554432, degreeTerms% "05248 1;05\
    251 -1;17947 -1;18161 -1;18470 -1;18891 -1;21863 -1;21994 -1;22550 -1;22617 -1;25673 -1;25\
    701 -1;25871 -1;25927 -1;26179 -1;26245 -1;26848 -1;26926 -1;25984 -1;26544 -1;26109 -1;26\
    655 -1;28143 -1;28209 -1;28928 -1;28974 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29\
    468 -1;29546 -1;29637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05251 R002.0936;17947 R003.0993;18161 R002.0941;18470 R003.0971;18891 R002.0942;21863 R003.098\
    6;21994 R002.0943;22550 R003.1003;22617 R002.0944;25673 R003.0994;25701 R002.0949;25871 R003.0\
    975;25927 R002.0950;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;25984 R003\
    .0995;26544 R002.0957;26109 R003.0979;26655 R002.0958;28143 R003.0990;28209 R002.0959;28928 R0\
    03.0980;28974 R003.0960;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 \
    R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-6450615) 67108864, degreeTerms% "05248 1;05\
    250 -1;18130 -1;18313 -1;22121 -1;22288 -1;19068 -1;19239 -1;22771 -1;22859 -1;25673 -1;25\
    701 -1;25871 -1;25927 -1;26179 -1;26245 -1;26848 -1;26926 -1;27526 -1;27581 -1;28330 -1;28\
    396 -1;27831 -1;27897 -1;29022 -1;29065 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29\
    468 -1;29546 -1;29637 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05250 R002.0936;18130 R003.0997;18313 R002.0945;22121 R003.0973;22288 R002.0946;19068 R003.098\
    7;19239 R002.0947;22771 R003.0974;22859 R002.0948;25673 R003.0994;25701 R002.0949;25871 R003.0\
    975;25927 R002.0950;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;27526 R003\
    .0998;27581 R003.0961;28330 R003.0981;28396 R003.0962;27831 R003.0991;27897 R003.0963;29022 R0\
    03.0982;29065 R003.0964;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 \
    R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (3505) 8388608, degreeTerms% "05248 1;05249 -1;21\
    824 -1;24177 -1;22229 -1;24239 -1;24660 -1;24818 -1;25786 -1;26461 -1;25984 -1;26544 -1;26109 \
    -1;26655 -1;28143 -1;28209 -1;28928 -1;28974 -1;27526 -1;27581 -1;28330 -1;28396 -1;27831 -1;2\
    7897 -1;29022 -1;29065 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29468 -1;29546 -1;2963\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05249 R002.0936;21824 R003.0999;24177 R002.0953;22229 R003.0977;24239 R002.0954;24660 R003.098\
    9;24818 R002.0955;25786 R003.0978;26461 R002.0956;25984 R003.0995;26544 R002.0957;26109 R003.0\
    979;26655 R002.0958;28143 R003.0990;28209 R002.0959;28928 R003.0980;28974 R003.0960;27526 R003\
    .0998;27581 R003.0961;28330 R003.0981;28396 R003.0962;27831 R003.0991;27897 R003.0963;29022 R0\
    03.0982;29065 R003.0964;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 \
    R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-586447) 67108864, degreeTerms% "00665 1;00671 -\
    1;01617 -1;02922 -1;01828 -1;03440 -1;02975 -1;03601 -1;03433 -1;03754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00671 P001.0478;01617 P002.0830;01828 P002.0769;02975 P002.0821;03433 P002.0771;02922 P002.082\
    9;03440 P002.0831;03601 P002.0832;03754 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-561071) 33554432, degreeTerms% "00665 1;00666 -\
    1;02147 -1;02922 -1;02971 -1;03440 -1;03172 -1;03601 -1;03590 -1;03754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00666 P001.0478;02147 P002.0833;02971 P002.0820;02922 P002.0829;03440 P002.0831;03172 P002.078\
    1;03590 P002.0813;03601 P002.0832;03754 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-356983) 67108864, degreeTerms% "00665 1;00675 -\
    1;01611 -1;01828 -1;02971 -1;03440 -1;02911 -1;03433 -1;03590 -1;03754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00675 P001.0478;01611 P002.0776;01828 P002.0769;02911 P002.0817;03433 P002.0771;02971 P002.082\
    0;03440 P002.0831;03590 P002.0813;03754 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (433351) 33554432, degreeTerms% "00665 1;00668 -\
    1;02136 -1;02975 -1;03172 -1;03601 -1;02911 -1;03433 -1;03590 -1;03754 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00668 P001.0478;02136 P002.0780;02911 P002.0817;02975 P002.0821;03433 P002.0771;03172 P002.078\
    1;03590 P002.0813;03601 P002.0832;03754 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-4702843) 67108864, degreeTerms% "02138 1;0\
    2142 -1;05261 -1;06457 -1;07521 -1;08968 -1;08703 -1;09215 -1;12054 -1;12179 -1;09889 -1;1\
    2670 -1;11032 -1;13442 -1;13516 -1;13719 -1;14003 -1;14279 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02142 P003.0966;05261 P003.0983;06457 P003.0968;07521 P003.0984;08968 P003.0970;08703 P003.098\
    5;09215 P003.0972;12054 P003.0986;12179 P003.0974;09889 P003.0987;12670 P003.0976;11032 P003.0\
    988;13442 P003.0978;13516 P003.0989;13719 P003.0980;14003 P003.0990;14279 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1529365) 33554432, degreeTerms% "02138 1;0\
    2147 -1;04594 -1;06457 -1;06491 -1;08968 -1;06693 -1;09215 -1;09240 -1;12179 -1;12405 -1;1\
    2670 -1;12699 -1;13442 -1;12918 -1;13719 -1;13750 -1;14279 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02147 P003.0966;04594 P003.0967;06457 P003.0968;06491 P003.0969;08968 P003.0970;06693 P003.097\
    1;09215 P003.0972;09240 P003.0973;12179 P003.0974;12405 P003.0975;12670 P003.0976;12699 P003.0\
    977;13442 P003.0978;12918 P003.0979;13719 P003.0980;13750 P003.0981;14279 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-3400217) 67108864, degreeTerms% "02138 1;0\
    2141 -1;05322 -1;07521 -1;06491 -1;08968 -1;08729 -1;12054 -1;09240 -1;12179 -1;09958 -1;1\
    1032 -1;12699 -1;13442 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02141 P003.0966;05322 P003.0991;06491 P003.0969;07521 P003.0984;08968 P003.0970;08729 P003.099\
    2;09240 P003.0973;12054 P003.0986;12179 P003.0974;09958 P003.0993;12699 P003.0977;11032 P003.0\
    988;13442 P003.0978;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3290301) 67108864, degreeTerms% "02138 1;0\
    2140 -1;05848 -1;08703 -1;06693 -1;09215 -1;08729 -1;12054 -1;09240 -1;12179 -1;12787 -1;1\
    3516 -1;12918 -1;13719 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02140 P003.0966;05848 R000.0302;06693 P003.0971;08703 P003.0985;09215 P003.0972;08729 P003.099\
    2;09240 P003.0973;12054 P003.0986;12179 P003.0974;12787 P003.1005;12918 P003.0979;13516 P003.0\
    989;13719 P003.0980;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-3215793) 33554432, degreeTerms% "02138 1;0\
    2139 -1;08641 -1;09889 -1;12405 -1;12670 -1;09958 -1;11032 -1;12699 -1;13442 -1;12787 -1;1\
    3516 -1;12918 -1;13719 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02139 P003.0966;08641 P003.0997;12405 P003.0975;09889 P003.0987;12670 P003.0976;09958 P003.099\
    3;12699 P003.0977;11032 P003.0988;13442 P003.0978;12787 P003.1005;12918 P003.0979;13516 P003.0\
    989;13719 P003.0980;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1735447) 33554432, degreeTerms% "01605 1;01617 \
    -1;04177 -1;05738 -1;04422 -1;06900 -1;05762 -1;08512 -1;06924 -1;09435 -1;07375 -1;10134 -1;0\
    8010 -1;10821 -1;10166 -1;11391 -1;10860 -1;11728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01617 P002.0776;04177 P002.0782;04422 P002.0783;05738 P002.0823;06900 P002.0785;05762 P002.082\
    4;06924 P002.0787;08512 P002.0815;09435 P002.0789;07375 P002.0790;08010 P002.0791;10134 P002.0\
    792;10821 P002.0793;10166 P002.0825;10860 P002.0826;11391 P002.0796;11728 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-5027461) 67108864, degreeTerms% "01605 1;01608 \
    -1;05260 -1;05738 -1;06498 -1;06900 -1;08383 -1;08512 -1;09254 -1;09435 -1;09886 -1;10134 -1;1\
    0512 -1;10821 -1;11166 -1;11391 -1;11573 -1;11728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01608 P002.0776;05260 P002.0807;05738 P002.0823;06498 P002.0799;06900 P002.0785;08383 P002.080\
    8;08512 P002.0815;09254 P002.0801;09435 P002.0789;09886 P002.0809;10134 P002.0792;10512 P002.0\
    803;10821 P002.0793;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-201917) 33554432, degreeTerms% "01605 1;01612 -\
    1;04299 -1;04422 -1;06498 -1;06900 -1;06524 -1;06924 -1;09254 -1;09435 -1;07697 -1;08010 -1;10\
    512 -1;10821 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01612 P002.0776;04299 P005.1849;04422 P002.0783;06498 P002.0799;06900 P002.0785;06524 P002.080\
    0;06924 P002.0787;09254 P002.0801;09435 P002.0789;07697 P005.1850;08010 P002.0791;10512 P002.0\
    803;10821 P002.0793;10594 P002.0804;10860 P002.0826;11573 P002.0805;11728 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-845889) 16777216, degreeTerms% "01605 1;01607 -\
    1;05321 -1;05762 -1;08383 -1;08512 -1;06524 -1;06924 -1;09254 -1;09435 -1;09954 -1;10166 -1;11\
    166 -1;11391 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01607 P002.0776;05321 P002.0816;05762 P002.0824;06524 P002.0800;06924 P002.0787;08383 P002.080\
    8;08512 P002.0815;09254 P002.0801;09435 P002.0789;09954 P002.0812;10166 P002.0825;10594 P002.0\
    804;10860 P002.0826;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-227153) 4194304, degreeTerms% "01605 1;0160\
    6 -1;07177 -1;07375 -1;09886 -1;10134 -1;07697 -1;08010 -1;10512 -1;10821 -1;09954 -1;1016\
    6 -1;11166 -1;11391 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01606 P002.0776;07177 P002.0811;07375 P002.0790;07697 P005.1850;08010 P002.0791;09886 P002.080\
    9;10134 P002.0792;10512 P002.0803;10821 P002.0793;09954 P002.0812;10166 P002.0825;10594 P002.0\
    804;10860 P002.0826;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1634371) 67108864, degreeTerms% "05255 1;05\
    261 -1;16310 -1;16977 -1;17091 -1;18566 -1;18162 -1;18892 -1;21995 -1;22619 -1;18312 -1;22\
    286 -1;19238 -1;22857 -1;25704 -1;25930 -1;26244 -1;26927 -1;24181 -1;24242 -1;24817 -1;26\
    465 -1;26551 -1;26662 -1;28210 -1;28975 -1;27580 -1;28395 -1;27896 -1;29064 -1;29181 -1;29\
    325 -1;29469 -1;29638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05261 R002.0936;16310 R002.0937;16977 R002.0938;17091 R002.0939;18566 R002.0940;18162 R002.094\
    1;18892 R002.0942;21995 R002.0943;22619 R002.0944;18312 R002.0945;22286 R002.0946;19238 R002.0\
    947;22857 R002.0948;25704 R002.0949;25930 R002.0950;26244 R002.0951;26927 R002.0952;24181 R002\
    .0953;24242 R002.0954;24817 R002.0955;26465 R002.0956;26551 R002.0957;26662 R002.0958;28210 R0\
    02.0959;28975 R003.0960;27580 R003.0961;28395 R003.0962;27896 R003.0963;29064 R003.0964;29181 \
    R003.0965;29325 R003.0966;29469 R003.0967;29638 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-626631) 67108864, degreeTerms% "05255 1;05260 -\
    1;16443 -1;16977 -1;18410 -1;18566 -1;18474 -1;18892 -1;22551 -1;22619 -1;22120 -1;22286 -1;22\
    769 -1;22857 -1;25874 -1;25930 -1;26849 -1;26927 -1;22234 -1;24242 -1;25791 -1;26465 -1;26114 \
    -1;26662 -1;28929 -1;28975 -1;28329 -1;28395 -1;29021 -1;29064 -1;29247 -1;29325 -1;29547 -1;2\
    9638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05260 R002.0936;16443 R003.0969;16977 R002.0938;18410 R003.1002;18566 R002.0940;18474 R003.097\
    1;18892 R002.0942;22551 R003.1003;22619 R002.0944;22120 R003.0973;22286 R002.0946;22769 R003.0\
    974;22857 R002.0948;25874 R003.0975;25930 R002.0950;26849 R003.0976;26927 R002.0952;22234 R003\
    .0977;24242 R002.0954;25791 R003.0978;26465 R002.0956;26114 R003.0979;26662 R002.0958;28929 R0\
    03.0980;28975 R003.0960;28329 R003.0981;28395 R003.0962;29021 R003.0982;29064 R003.0964;29247 \
    R003.0983;29325 R003.0966;29547 R003.0984;29638 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-2843775) 67108864, degreeTerms% "05255 1;05\
    259 -1;16884 -1;17091 -1;18410 -1;18566 -1;21864 -1;21995 -1;22551 -1;22619 -1;19067 -1;19\
    238 -1;22769 -1;22857 -1;26178 -1;26244 -1;26849 -1;26927 -1;24659 -1;24817 -1;25791 -1;26\
    465 -1;28144 -1;28210 -1;28929 -1;28975 -1;27830 -1;27896 -1;29021 -1;29064 -1;29391 -1;29\
    469 -1;29547 -1;29638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05259 R002.0936;16884 R003.0985;17091 R002.0939;18410 R003.1002;18566 R002.0940;21864 R003.098\
    6;21995 R002.0943;22551 R003.1003;22619 R002.0944;19067 R003.0987;19238 R002.0947;22769 R003.0\
    974;22857 R002.0948;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;24659 R003\
    .0989;24817 R002.0955;25791 R003.0978;26465 R002.0956;28144 R003.0990;28210 R002.0959;28929 R0\
    03.0980;28975 R003.0960;27830 R003.0991;27896 R003.0963;29021 R003.0982;29064 R003.0964;29391 \
    R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1969093) 67108864, degreeTerms% "05255 1;05\
    258 -1;17948 -1;18162 -1;18474 -1;18892 -1;21864 -1;21995 -1;22551 -1;22619 -1;25676 -1;25\
    704 -1;25874 -1;25930 -1;26178 -1;26244 -1;26849 -1;26927 -1;25989 -1;26551 -1;26114 -1;26\
    662 -1;28144 -1;28210 -1;28929 -1;28975 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29\
    469 -1;29547 -1;29638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05258 R002.0936;17948 R003.0993;18162 R002.0941;18474 R003.0971;18892 R002.0942;21864 R003.098\
    6;21995 R002.0943;22551 R003.1003;22619 R002.0944;25676 R003.0994;25704 R002.0949;25874 R003.0\
    975;25930 R002.0950;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;25989 R003\
    .0995;26551 R002.0957;26114 R003.0979;26662 R002.0958;28144 R003.0990;28210 R002.0959;28929 R0\
    03.0980;28975 R003.0960;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 \
    R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-3076689) 33554432, degreeTerms% "05255 1;05\
    257 -1;18133 -1;18312 -1;22120 -1;22286 -1;19067 -1;19238 -1;22769 -1;22857 -1;25676 -1;25\
    704 -1;25874 -1;25930 -1;26178 -1;26244 -1;26849 -1;26927 -1;27525 -1;27580 -1;28329 -1;28\
    395 -1;27830 -1;27896 -1;29021 -1;29064 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29\
    469 -1;29547 -1;29638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05257 R002.0936;18133 R003.0997;18312 R002.0945;22120 R003.0973;22286 R002.0946;19067 R003.098\
    7;19238 R002.0947;22769 R003.0974;22857 R002.0948;25676 R003.0994;25704 R002.0949;25874 R003.0\
    975;25930 R002.0950;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;27525 R003\
    .0998;27580 R003.0961;28329 R003.0981;28395 R003.0962;27830 R003.0991;27896 R003.0963;29021 R0\
    03.0982;29064 R003.0964;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 \
    R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-220993) 33554432, degreeTerms% "05255 1;05\
    256 -1;21829 -1;24181 -1;22234 -1;24242 -1;24659 -1;24817 -1;25791 -1;26465 -1;25989 -1;26\
    551 -1;26114 -1;26662 -1;28144 -1;28210 -1;28929 -1;28975 -1;27525 -1;27580 -1;28329 -1;28\
    395 -1;27830 -1;27896 -1;29021 -1;29064 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29\
    469 -1;29547 -1;29638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05256 R002.0936;21829 R003.0999;24181 R002.0953;22234 R003.0977;24242 R002.0954;24659 R003.098\
    9;24817 R002.0955;25791 R003.0978;26465 R002.0956;25989 R003.0995;26551 R002.0957;26114 R003.0\
    979;26662 R002.0958;28144 R003.0990;28210 R002.0959;28929 R003.0980;28975 R003.0960;27525 R003\
    .0998;27580 R003.0961;28329 R003.0981;28395 R003.0962;27830 R003.0991;27896 R003.0963;29021 R0\
    03.0982;29064 R003.0964;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 \
    R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-125693) 16777216, degreeTerms% "00531 1;00535 \
    -1;01459 -1;02803 -1;01756 -1;03283 -1;02801 -1;03532 -1;03282 -1;03649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00535 P001.0478;01459 P002.0768;01756 P002.0909;02801 P002.0770;03282 P002.0771;02803 P002.077\
    2;03283 P003.1007;03532 P002.0774;03649 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-227617) 33554432, degreeTerms% "00531 1;00532 \
    -1;02216 -1;02803 -1;02798 -1;03283 -1;03271 -1;03532 -1;03528 -1;03649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00532 P001.0478;02216 P002.0814;02798 P002.0778;02803 P002.0772;03283 P003.1007;03271 P002.078\
    1;03528 P002.0779;03532 P002.0774;03649 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-869617) 67108864, degreeTerms% "00531 1;00538 \
    -1;01455 -1;01756 -1;02798 -1;03283 -1;02796 -1;03282 -1;03528 -1;03649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00538 P001.0478;01455 P002.0776;01756 P002.0909;02796 P002.0777;03282 P002.0771;02798 P002.077\
    8;03283 P003.1007;03528 P002.0779;03649 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-317097) 33554432, degreeTerms% "00531 1;00533 \
    -1;02210 -1;02801 -1;03271 -1;03532 -1;02796 -1;03282 -1;03528 -1;03649 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00533 P001.0478;02210 P002.0780;02796 P002.0777;02801 P002.0770;03282 P002.0771;03271 P002.078\
    1;03528 P002.0779;03532 P002.0774;03649 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-8361) 4194304, degreeTerms% "02208 1;02211 -1;\
    05268 -1;06590 -1;07478 -1;09032 -1;08843 -1;09323 -1;12087 -1;12202 -1;09805 -1;12592 -1;1097\
    5 -1;13393 -1;13603 -1;13806 -1;14028 -1;14304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02211 P003.0966;05268 P003.0991;06590 P003.0969;07478 P003.0984;09032 P003.0970;08843 P003.099\
    2;09323 P003.0973;12087 P003.0986;12202 P003.0974;09805 P003.0993;12592 P003.1002;10975 P003.0\
    988;13393 P003.0978;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-106627) 33554432, degreeTerms% "02208 1;02216 -\
    1;04623 -1;06590 -1;06589 -1;09032 -1;06808 -1;09323 -1;09321 -1;12202 -1;12426 -1;12592 -1;12\
    591 -1;13393 -1;13026 -1;13806 -1;13805 -1;14304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02216 P003.0966;04623 P003.0967;06589 P003.0968;06590 P003.0969;09032 P003.0970;06808 P003.097\
    1;09321 P003.0972;09323 P003.0973;12202 P003.0974;12426 P003.0975;12591 P003.0976;12592 P003.1\
    002;13393 P003.0978;13026 P003.0979;13805 P003.1008;13806 P003.1009;14304 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-143097) 67108864, degreeTerms% "02208 1;02212 -\
    1;05266 -1;07478 -1;06589 -1;09032 -1;08841 -1;12087 -1;09321 -1;12202 -1;09804 -1;10975 -1;12\
    591 -1;13393 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02212 P003.0966;05266 P003.0983;06589 P003.0968;07478 P003.0984;09032 P003.0970;08841 P003.098\
    5;09321 P003.0972;12087 P003.0986;12202 P003.0974;09804 P003.0987;12591 P003.0976;10975 P003.0\
    988;13393 P003.0978;13602 P003.1010;13805 P003.1008;14028 P003.0990;14304 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-763469) 67108864, degreeTerms% "02208 1;02210 -\
    1;05882 -1;08843 -1;06808 -1;09323 -1;08841 -1;12087 -1;09321 -1;12202 -1;12828 -1;13603 -1;13\
    026 -1;13806 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02210 P003.0966;05882 P003.0995;06808 P003.0971;08841 P003.0985;09321 P003.0972;08843 P003.099\
    2;09323 P003.0973;12087 P003.0986;12202 P003.0974;12828 P003.1003;13026 P003.0979;13602 P003.1\
    010;13805 P003.1008;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1386209) 67108864, degreeTerms% "02208 1;02209 \
    -1;08600 -1;09805 -1;12426 -1;12592 -1;09804 -1;10975 -1;12591 -1;13393 -1;12828 -1;13603 -1;1\
    3026 -1;13806 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02209 P003.0966;08600 P003.0997;12426 P003.0975;09804 P003.0987;12591 P003.0976;09805 P003.099\
    3;12592 P003.1002;10975 P003.0988;13393 P003.0978;12828 P003.1003;13026 P003.0979;13602 P003.1\
    010;13805 P003.1008;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-575637) 67108864, degreeTerms% "01449 1;01459 -\
    1;04129 -1;05690 -1;04374 -1;06814 -1;05688 -1;08480 -1;06813 -1;09360 -1;07298 -1;10054 -1;07\
    868 -1;10729 -1;10052 -1;11303 -1;10727 -1;11638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01459 P002.0776;04129 P002.0782;04374 R003.1004;05688 P002.0784;06813 P002.0785;05690 P002.078\
    6;06814 R003.1005;08480 P002.0788;09360 P002.0789;07298 P002.0790;07868 P002.0791;10052 P002.0\
    792;10727 P002.0793;10054 P002.0794;10729 P002.0795;11303 P002.0796;11638 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (25739) 8388608, degreeTerms% "01449 1;01451 -1;0\
    5267 -1;05690 -1;06407 -1;06814 -1;08396 -1;08480 -1;09180 -1;09360 -1;09802 -1;10054 -1;1041\
    4 -1;10729 -1;11078 -1;11303 -1;11483 -1;11638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01451 P002.0776;05267 P002.0816;05690 P002.0786;06407 P002.0800;06814 R003.1005;08396 P002.080\
    8;08480 P002.0788;09180 P002.0801;09360 P002.0789;09802 P002.0812;10054 P002.0794;10414 P002.0\
    804;10729 P002.0795;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-33489) 16777216, degreeTerms% "01449 1;0145\
    5 -1;04257 -1;04374 -1;06407 -1;06814 -1;06405 -1;06813 -1;09180 -1;09360 -1;07628 -1;0786\
    8 -1;10414 -1;10729 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01455 P002.0776;04257 P002.0798;04374 R003.1004;06405 P002.0799;06813 P002.0785;06407 P002.080\
    0;06814 R003.1005;09180 P002.0801;09360 P002.0789;07628 P002.0802;07868 P002.0791;10412 P002.0\
    803;10727 P002.0793;10414 P002.0804;10729 P002.0795;11483 P002.0805;11638 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-614983) 67108864, degreeTerms% "01449 1;01452 -\
    1;05265 -1;05688 -1;08396 -1;08480 -1;06405 -1;06813 -1;09180 -1;09360 -1;09800 -1;10052 -1;11\
    078 -1;11303 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01452 P002.0776;05265 P002.0807;05688 P002.0784;06405 P002.0799;06813 P002.0785;08396 P002.080\
    8;08480 P002.0788;09180 P002.0801;09360 P002.0789;09800 P002.0809;10052 P002.0792;10412 P002.0\
    803;10727 P002.0793;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (47539) 8388608, degreeTerms% "01449 1;01450 -1;0\
    7098 -1;07298 -1;09802 -1;10054 -1;07628 -1;07868 -1;10414 -1;10729 -1;09800 -1;10052 -1;1107\
    8 -1;11303 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01450 P002.0776;07098 P002.0811;07298 P002.0790;07628 P002.0802;07868 P002.0791;09800 P002.080\
    9;10052 P002.0792;10412 P002.0803;10727 P002.0793;09802 P002.0812;10054 P002.0794;10414 P002.0\
    804;10729 P002.0795;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-259327) 33554432, degreeTerms% "05262 1;05268 -\
    1;16311 -1;16978 -1;17080 -1;18567 -1;18172 -1;18899 -1;21997 -1;22620 -1;18298 -1;22271 -1;19\
    225 -1;22843 -1;25705 -1;25931 -1;26227 -1;26928 -1;24196 -1;24256 -1;24801 -1;26481 -1;26582 \
    -1;26703 -1;28211 -1;28976 -1;27565 -1;28378 -1;27879 -1;29046 -1;29182 -1;29326 -1;29470 -1;2\
    9639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05268 R002.0936;16311 R002.0937;16978 R002.0938;17080 R002.0939;18567 R002.0940;18172 R002.094\
    1;18899 R002.0942;21997 R002.0943;22620 R002.0944;18298 R002.0945;22271 R002.0946;19225 R002.0\
    947;22843 R002.0948;25705 R003.1006;25931 R003.1007;26227 R002.0951;26928 R002.0952;24196 R002\
    .0953;24256 R002.0954;24801 R002.0955;26481 R002.0956;26582 R002.0957;26703 R002.0958;28211 R0\
    02.0959;28976 R003.0960;27565 R003.0961;28378 R003.0962;27879 R003.0963;29046 R003.0964;29182 \
    R003.0965;29326 R003.0966;29470 R003.0967;29639 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-92125) 33554432, degreeTerms% "05262 1;05267 -\
    1;16456 -1;16978 -1;18411 -1;18567 -1;18502 -1;18899 -1;22553 -1;22620 -1;22108 -1;22271 -1;22\
    754 -1;22843 -1;25884 -1;25931 -1;26850 -1;26928 -1;22265 -1;24256 -1;25817 -1;26481 -1;26151 \
    -1;26703 -1;28930 -1;28976 -1;28312 -1;28378 -1;29003 -1;29046 -1;29248 -1;29326 -1;29548 -1;2\
    9639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05267 R002.0936;16456 R003.0969;16978 R002.0938;18411 R003.0970;18567 R002.0940;18502 R003.097\
    1;18899 R002.0942;22553 R003.0972;22620 R002.0944;22108 R003.0973;22271 R002.0946;22754 R003.0\
    974;22843 R002.0948;25884 R003.0975;25931 R003.1007;26850 R003.0976;26928 R002.0952;22265 R003\
    .0977;24256 R002.0954;25817 R003.0978;26481 R002.0956;26151 R003.0979;26703 R002.0958;28930 R0\
    03.0980;28976 R003.0960;28312 R003.0981;28378 R003.0962;29003 R003.0982;29046 R003.0964;29248 \
    R003.0983;29326 R003.0966;29548 R003.0984;29639 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (194431) 16777216, degreeTerms% "05262 1;05266 -\
    1;16875 -1;17080 -1;18411 -1;18567 -1;21867 -1;21997 -1;22553 -1;22620 -1;19053 -1;19225 -1;22\
    754 -1;22843 -1;26161 -1;26227 -1;26850 -1;26928 -1;24648 -1;24801 -1;25817 -1;26481 -1;28145 \
    -1;28211 -1;28930 -1;28976 -1;27813 -1;27879 -1;29003 -1;29046 -1;29392 -1;29470 -1;29548 -1;2\
    9639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05266 R002.0936;16875 R003.0985;17080 R002.0939;18411 R003.0970;18567 R002.0940;21867 R003.098\
    6;21997 R002.0943;22553 R003.0972;22620 R002.0944;19053 R003.0987;19225 R002.0947;22754 R003.0\
    974;22843 R002.0948;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;24648 R003\
    .0989;24801 R002.0955;25817 R003.0978;26481 R002.0956;28145 R003.0990;28211 R002.0959;28930 R0\
    03.0980;28976 R003.0960;27813 R003.0991;27879 R003.0963;29003 R003.0982;29046 R003.0964;29392 \
    R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-594319) 67108864, degreeTerms% "05262 1;05\
    265 -1;17950 -1;18172 -1;18502 -1;18899 -1;21867 -1;21997 -1;22553 -1;22620 -1;25677 -1;25\
    705 -1;25884 -1;25931 -1;26161 -1;26227 -1;26850 -1;26928 -1;26017 -1;26582 -1;26151 -1;26\
    703 -1;28145 -1;28211 -1;28930 -1;28976 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29\
    470 -1;29548 -1;29639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05265 R002.0936;17950 R003.0993;18172 R002.0941;18502 R003.0971;18899 R002.0942;21867 R003.098\
    6;21997 R002.0943;22553 R003.0972;22620 R002.0944;25677 R003.0994;25705 R003.1006;25884 R003.0\
    975;25931 R003.1007;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;26017 R003\
    .0995;26582 R002.0957;26151 R003.0979;26703 R002.0958;28145 R003.0990;28211 R002.0959;28930 R0\
    03.0980;28976 R003.0960;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 \
    R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-167551) 67108864, degreeTerms% "05262 1;05\
    264 -1;18119 -1;18298 -1;22108 -1;22271 -1;19053 -1;19225 -1;22754 -1;22843 -1;25677 -1;25\
    705 -1;25884 -1;25931 -1;26161 -1;26227 -1;26850 -1;26928 -1;27510 -1;27565 -1;28312 -1;28\
    378 -1;27813 -1;27879 -1;29003 -1;29046 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29\
    470 -1;29548 -1;29639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05264 R002.0936;18119 R003.0997;18298 R002.0945;22108 R003.0973;22271 R002.0946;19053 R003.098\
    7;19225 R002.0947;22754 R003.0974;22843 R002.0948;25677 R003.0994;25705 R003.1006;25884 R003.0\
    975;25931 R003.1007;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;27510 R003\
    .0998;27565 R003.0961;28312 R003.0981;28378 R003.0962;27813 R003.0991;27879 R003.0963;29003 R0\
    03.0982;29046 R003.0964;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 \
    R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-439931) 67108864, degreeTerms% "05262 1;05\
    263 -1;21852 -1;24196 -1;22265 -1;24256 -1;24648 -1;24801 -1;25817 -1;26481 -1;26017 -1;26\
    582 -1;26151 -1;26703 -1;28145 -1;28211 -1;28930 -1;28976 -1;27510 -1;27565 -1;28312 -1;28\
    378 -1;27813 -1;27879 -1;29003 -1;29046 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29\
    470 -1;29548 -1;29639 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "05263 R002.0936;21852 R003.0999;24196 R002.0953;22265 R003.0977;24256 R002.0954;24648 R003.098\
    9;24801 R002.0955;25817 R003.0978;26481 R002.0956;26017 R003.0995;26582 R002.0957;26151 R003.0\
    979;26703 R002.0958;28145 R003.0990;28211 R002.0959;28930 R003.0980;28976 R003.0960;27510 R003\
    .0998;27565 R003.0961;28312 R003.0981;28378 R003.0962;27813 R003.0991;27879 R003.0963;29003 R0\
    03.0982;29046 R003.0964;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 \
    R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (97487) 67108864, degreeTerms% "00561 1;0057\
    1 -1;01479 -1;02858 -1;01771 -1;03320 -1;02816 -1;03558 -1;03302 -1;03681 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00571 P001.0478;01479 P002.0776;01771 P002.0909;02816 P002.0777;03302 P002.0771;02858 P002.077\
    8;03320 P003.1007;03558 P002.0779;03681 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05360
end
end
