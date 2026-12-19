/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.Degree.B0048.FirstHalf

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
section
section
section
end
end

/- ENReplay.Batches.Degree.B0051 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03264


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-555899599536561643816638615900859657)
    6928187166872959493434445777785061376, degreeTerms%
    "04453 1;04456 -1;16116 -1;16131 -1;17586 -2;17625 -2;20711 -1;20765 -1;17589 -2;17631 -2;2071\
    2 -4;20766 -4;21435 -2;21485 -2;20716 -1;20773 -1;21436 -2;21486 -2;21536 -1;21547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04456 P002.0837;16116 R000.0039;16131 R000.0008;17586 R000.0040;17625 R000.0010;17586 R000.004\
    1;17625 R000.0012;20711 R000.0042;20765 R000.0014;17589 R000.0043;17631 R000.0016;20712 R000.0\
    044;20766 R000.0018;20712 R000.0045;20766 R000.0020;21435 R000.0046;21485 R000.0022;17589 R000\
    .0047;17631 R000.0024;20712 R000.0048;20766 R000.0026;20712 R000.0049;20766 R000.0028;21435 R0\
    00.0050;21485 R000.0030;20716 R000.0051;20773 R000.0032;21436 R000.0052;21486 R000.0034;21436 \
    R000.0053;21486 R000.0036;21536 R000.0054;21547 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.More.x4Mask510At1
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
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-18958460923526141126419629203748685)
    1732046791718239873358611444446265344, degreeTerms%
    "04453 1;04455 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;\
      20658 -2;20698 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -\
      1;21436 -1;21486 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04455 R000.0068;17517 R000.0055;17570 R000.0009;17586 R000.0040;17625 R000.0010;20657 R000.005\
    6;20697 R000.0013;20711 R000.0042;20765 R000.0014;20658 R000.0057;20698 R000.0017;20712 R000.0\
    044;20766 R000.0018;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20658 R000\
    .0059;20698 R000.0025;20712 R000.0048;20766 R000.0026;21387 R000.0060;21423 R000.0029;21435 R0\
    00.0050;21485 R000.0030;21388 R000.0061;21424 R000.0033;21436 R000.0052;21486 R000.0034;21523 \
    R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4Mask510At2
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-91819) 8388608, degreeTerms% "04453 1;0445\
    5 -1;17517 -1;17570 -1;17586 -1;17625 -1;20657 -1;20697 -1;20711 -1;20765 -1;20658 -2;2069\
    8 -2;20712 -2;20766 -2;21387 -2;21423 -2;21435 -2;21485 -2;21388 -1;21424 -1;21436 -1;2148\
    6 -1;21523 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04453 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-274017966174042606519759083116508203)
    3464093583436479746717222888892530688, degreeTerms%
    "04453 1;04454 -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;\
      21387 -1;21423 -1;21435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -\
      2;21436 -2;21486 -2;21523 -1;21530 -1;21536 -1;21547 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04454 R000.0069;17522 R000.0070;17580 R000.0015;17589 R000.0043;17631 R000.0016;20658 R000.005\
    7;20698 R000.0017;20712 R000.0044;20766 R000.0018;20658 R000.0065;20698 R000.0019;20712 R000.0\
    045;20766 R000.0020;21387 R000.0058;21423 R000.0021;21435 R000.0046;21485 R000.0022;20665 R000\
    .0071;20705 R000.0031;20716 R000.0051;20773 R000.0032;21388 R000.0061;21424 R000.0033;21436 R0\
    00.0052;21486 R000.0034;21388 R000.0067;21424 R000.0035;21436 R000.0053;21486 R000.0036;21523 \
    R000.0062;21530 R000.0037;21536 R000.0054;21547 R000.0038"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4Mask510At4
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-5308469) 67108864, degreeTerms% "04453 1;04454 \
    -1;17522 -1;17580 -1;17589 -1;17631 -1;20658 -2;20698 -2;20712 -2;20766 -2;21387 -1;21423 -1;2\
    1435 -1;21485 -1;20665 -1;20705 -1;20716 -1;20773 -1;21388 -2;21424 -2;21436 -2;21486 -2;2152\
    3 -1;21530 -1;21536 -1;21547 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-230507950761100411543398880161)
    20282409603651670423947251286016, degreeTerms%
    "04458 1;04461 -1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;2070\
    7 -3;20774 -3;21425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04461 R000.0072;16111 R000.0007;16132 R000.0008;17571 R000.0009;17626 R000.0010;17582 R000.001\
    1;17632 R000.0012;20699 R000.0013;20767 R000.0014;17582 R000.0015;17632 R000.0016;20699 R000.0\
    017;20767 R000.0018;20707 R000.0019;20774 R000.0020;21425 R000.0021;21487 R000.0022;17582 R000\
    .0023;17632 R000.0024;20699 R000.0025;20767 R000.0026;20707 R000.0027;20774 R000.0028;21425 R0\
    00.0029;21487 R000.0030;20707 R000.0031;20774 R000.0032;21425 R000.0033;21487 R000.0034;21432 \
    R000.0035;21493 R000.0036;21533 R000.0037;21548 R000.0038"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.More.x4Mask510At0
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-762687) 67108864, degreeTerms% "04458 1;04461 -\
    1;16111 -1;16132 -1;17571 -1;17626 -1;17582 -3;17632 -3;20699 -3;20767 -3;20707 -3;20774 -3;21\
    425 -3;21487 -3;21432 -1;21493 -1;21533 -1;21548 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-69799196282976762849171300572591117)
    6928187166872959493434445777785061376, degreeTerms%
    "04458 1;04460 -1;17518 -1;17571 -2;17626 -1;20659 -3;20699 -6;20767 -3;21389 -3;21425 -6;2148\
    7 -3;21524 -1;21533 -2;21548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04460 P002.0837;17518 R000.0055;17571 R000.0009;17571 R000.0040;17626 R000.0010;20659 R000.005\
    6;20699 R000.0013;20699 R000.0042;20767 R000.0014;20659 R000.0057;20699 R000.0017;20699 R000.0\
    044;20767 R000.0018;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20659 R000\
    .0059;20699 R000.0025;20699 R000.0048;20767 R000.0026;21389 R000.0060;21425 R000.0029;21425 R0\
    00.0050;21487 R000.0030;21389 R000.0061;21425 R000.0033;21425 R000.0052;21487 R000.0034;21524 \
    R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.More.x4Mask510At2
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04458 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-9058504521038059972818889712375579)
    659827349225996142231851978836672512, degreeTerms%
    "04458 1;04459 -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;2077\
    4 -2;21389 -2;21425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04459 R000.0063;17523 R000.0064;17582 R000.0011;17582 R000.0041;17632 R000.0012;20659 R000.005\
    6;20699 R000.0013;20699 R000.0042;20767 R000.0014;20666 R000.0065;20707 R000.0019;20707 R000.0\
    045;20774 R000.0020;21389 R000.0058;21425 R000.0021;21425 R000.0046;21487 R000.0022;20666 R000\
    .0066;20707 R000.0027;20707 R000.0049;20774 R000.0028;21389 R000.0060;21425 R000.0029;21425 R0\
    00.0050;21487 R000.0030;21395 R000.0067;21432 R000.0035;21432 R000.0053;21493 R000.0036;21524 \
    R000.0062;21533 R000.0037;21533 R000.0054;21548 R000.0038"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.More.x4Mask510At3
      witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 -\
    1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;21\
    425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-921309) 67108864, degreeTerms% "04458 1;04459 \
    -1;17523 -1;17582 -2;17632 -1;20659 -1;20699 -2;20767 -1;20666 -2;20707 -4;20774 -2;21389 -2;2\
    1425 -4;21487 -2;21395 -1;21432 -2;21493 -1;21524 -1;21533 -2;21548 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (487238171330262858640171784793)
    20282409603651670423947251286016, degreeTerms%
    "04462 1;04465 -1;16112 -1;16133 -1;17572 -1;17628 -2;17581 -1;20700 -1;20768 -1;17583 -2;\
      17633 -2;20701 -2;20769 -4;20706 -2;21426 -2;21488 -2;20708 -1;20775 -1;21427 -1;21489 -\
      2;21431 -1;21534 -1;21549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.001\
    1;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0\
    017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000\
    .0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R0\
    00.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 \
    R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.More.x4Mask510At0
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (1612135) 67108864, degreeTerms% "04462 1;04465 \
    -1;16112 -1;16133 -1;17581 -1;17628 -2;17572 -1;20700 -1;20768 -1;17583 -2;17633 -2;20706 -2;2\
    0769 -4;20701 -2;21426 -2;21488 -2;20708 -1;20775 -1;21431 -1;21489 -2;21427 -1;21534 -1;2154\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04465 R000.0073;16112 R000.0007;16133 R000.0008;17572 R000.0009;17628 R000.0010;17581 R000.001\
    1;17628 R000.0074;20700 R000.0013;20768 R000.0014;17583 R000.0015;17633 R000.0016;20701 R000.0\
    017;20769 R000.0018;20706 R000.0019;20769 R000.0075;21426 R000.0021;21488 R000.0022;17583 R000\
    .0023;17633 R000.0024;20701 R000.0025;20769 R000.0026;20706 R000.0027;20769 R000.0076;21426 R0\
    00.0029;21488 R000.0030;20708 R000.0031;20775 R000.0032;21427 R000.0033;21489 R000.0034;21431 \
    R000.0035;21489 R000.0077;21534 R000.0037;21549 R000.0038"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.More.x4Mask510At0
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-67004648451298288956245770877)
    2535301200456458802993406410752, degreeTerms%
    "04462 1;04464 -1;17519 -1;17572 -1;17581 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;\
      20701 -2;20706 -2;20769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21427 -1;21431 -1;21489 -\
      1;21525 -1;21534 -2;21549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.005\
    6;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0\
    044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000\
    .0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R0\
    00.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 \
    R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.More.x4Mask510At2
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-443399) 16777216, degreeTerms% "04462 1;04464 \
    -1;17519 -1;17581 -1;17572 -1;17628 -1;20660 -1;20700 -2;20768 -1;20661 -2;20706 -2;20701 -2;2\
    0769 -2;21390 -2;21426 -4;21488 -2;21391 -1;21431 -1;21427 -1;21489 -1;21525 -1;21534 -2;2154\
    9 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04464 R000.0073;17519 R000.0055;17572 R000.0009;17581 R000.0040;17628 R000.0010;20660 R000.005\
    6;20700 R000.0013;20700 R000.0078;20768 R000.0014;20661 R000.0057;20701 R000.0017;20706 R000.0\
    044;20769 R000.0018;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20661 R000\
    .0059;20701 R000.0025;20706 R000.0048;20769 R000.0026;21390 R000.0060;21426 R000.0029;21426 R0\
    00.0080;21488 R000.0030;21391 R000.0061;21427 R000.0033;21431 R000.0052;21489 R000.0034;21525 \
    R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.More.x4Mask510At2
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2395699614475736255063126237909)
    20282409603651670423947251286016, degreeTerms%
    "04462 1;04463 -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;\
      21426 -2;21488 -1;20667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -\
      1;21534 -2;21549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.005\
    7;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0\
    045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000\
    .0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R0\
    00.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 \
    R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.More.x4Mask510At4
      witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03280


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨510, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04462 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-7926707) 67108864, degreeTerms% "04462 1;04463 \
    -1;17524 -1;17583 -2;17633 -1;20661 -2;20701 -2;20706 -2;20769 -2;21390 -1;21426 -2;21488 -1;2\
    0667 -1;20708 -2;20775 -1;21391 -2;21427 -2;21431 -2;21489 -2;21525 -1;21534 -2;21549 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04463 R000.0069;17524 R000.0070;17583 R000.0015;17583 R000.0082;17633 R000.0016;20661 R000.005\
    7;20701 R000.0017;20706 R000.0044;20769 R000.0018;20661 R000.0083;20706 R000.0019;20701 R000.0\
    045;20769 R000.0075;21390 R000.0058;21426 R000.0021;21426 R000.0079;21488 R000.0022;20667 R000\
    .0071;20708 R000.0031;20708 R000.0084;20775 R000.0032;21391 R000.0061;21427 R000.0033;21431 R0\
    00.0052;21489 R000.0034;21391 R000.0085;21431 R000.0035;21427 R000.0053;21489 R000.0077;21525 \
    R000.0062;21534 R000.0037;21534 R000.0081;21549 R000.0038"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.More.x4Mask510At4
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -\
    1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04468 R000.0086;16117 R000.0087;16134 R000.0088;17592 R000.0089;17636 R000.0090;17592 R000.009\
    1;17636 R000.0092;20720 R000.0093;20779 R000.0094;17592 R000.0095;17636 R000.0096;20720 R000.0\
    097;20779 R000.0098;20720 R000.0099;20779 R000.0100;21443 R000.0101;21497 R000.0102;17592 R000\
    .0103;17636 R000.0104;20720 R000.0105;20779 R000.0106;20720 R000.0107;20779 R000.0108;21443 R0\
    00.0109;21497 R000.0110;20720 R000.0111;20779 R000.0112;21443 R000.0113;21497 R000.0114;21443 \
    R000.0115;21497 R000.0116;21537 R000.0117;21550 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
      witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-184041) 67108864, degreeTerms% "04466 1;04468 -\
    1;16117 -1;16134 -1;17592 -4;17636 -4;20720 -6;20779 -6;21443 -4;21497 -4;21537 -1;21550 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04466 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;\
    17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;2153\
    7 -2;21550 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04467 R000.0119;17527 R000.0120;17592 R000.0089;17592 R000.0121;17636 R000.0090;20671 R000.012\
    2;20720 R000.0093;20720 R000.0123;20779 R000.0094;20671 R000.0124;20720 R000.0097;20720 R000.0\
    125;20779 R000.0098;21399 R000.0126;21443 R000.0101;21443 R000.0127;21497 R000.0102;20671 R000\
    .0128;20720 R000.0105;20720 R000.0129;20779 R000.0106;21399 R000.0130;21443 R000.0109;21443 R0\
    00.0131;21497 R000.0110;21399 R000.0132;21443 R000.0113;21443 R000.0133;21497 R000.0114;21526 \
    R000.0134;21537 R000.0117;21537 R000.0135;21550 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;\
    17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;2153\
    7 -2;21550 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;\
    17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;2153\
    7 -2;21550 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (30051) 67108864, degreeTerms% "04466 1;04467 -1;\
    17527 -1;17592 -2;17636 -1;20671 -3;20720 -6;20779 -3;21399 -3;21443 -6;21497 -3;21526 -1;2153\
    7 -2;21550 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (639501) 67108864, degreeTerms% "04469 1;0447\
    3 -1;16118 -1;16135 -1;17593 -1;17637 -1;17595 -3;17638 -3;20722 -3;20781 -3;20723 -3;2078\
    2 -3;21445 -3;21499 -3;21446 -1;21500 -1;21539 -1;21552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04473 P002.0881;16118 R000.0087;16135 R000.0088;17593 R000.0089;17637 R000.0090;17595 R000.009\
    1;17638 R000.0092;20722 R000.0093;20781 R000.0094;17595 R000.0095;17638 R000.0096;20722 R000.0\
    097;20781 R000.0098;20723 R000.0099;20782 R000.0100;21445 R000.0101;21499 R000.0102;17595 R000\
    .0103;17638 R000.0104;20722 R000.0105;20781 R000.0106;20723 R000.0107;20782 R000.0108;21445 R0\
    00.0109;21499 R000.0110;20723 R000.0111;20782 R000.0112;21445 R000.0113;21499 R000.0114;21446 \
    R000.0115;21500 R000.0116;21539 R000.0117;21552 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-23845) 8388608, degreeTerms% "04469 1;04472 -1;\
    16120 -1;16135 -1;17596 -1;17637 -1;17597 -3;17638 -3;20724 -3;20781 -3;20725 -3;20782 -3;2144\
    7 -3;21499 -3;21448 -1;21500 -1;21540 -1;21552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04472 P002.0881;16120 R000.0136;16135 R000.0088;17596 R000.0121;17637 R000.0090;17597 R000.013\
    7;17638 R000.0092;20724 R000.0123;20781 R000.0094;17597 R000.0138;17638 R000.0096;20724 R000.0\
    125;20781 R000.0098;20725 R000.0139;20782 R000.0100;21447 R000.0127;21499 R000.0102;17597 R000\
    .0140;17638 R000.0104;20724 R000.0129;20781 R000.0106;20725 R000.0141;20782 R000.0108;21447 R0\
    00.0131;21499 R000.0110;20725 R000.0142;20782 R000.0112;21447 R000.0133;21499 R000.0114;21448 \
    R000.0143;21500 R000.0116;21540 R000.0135;21552 R000.0118"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4Mask511At1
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (125541) 33554432, degreeTerms% "04469 1;0447\
    1 -1;17528 -1;17593 -1;17596 -1;17637 -1;20672 -3;20722 -3;20724 -3;20781 -3;21400 -3;2144\
    5 -3;21447 -3;21499 -3;21527 -1;21539 -1;21540 -1;21552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04471 P002.0881;17528 R000.0120;17593 R000.0089;17596 R000.0121;17637 R000.0090;20672 R000.012\
    2;20722 R000.0093;20724 R000.0123;20781 R000.0094;20672 R000.0124;20722 R000.0097;20724 R000.0\
    125;20781 R000.0098;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20672 R000\
    .0128;20722 R000.0105;20724 R000.0129;20781 R000.0106;21400 R000.0130;21445 R000.0109;21447 R0\
    00.0131;21499 R000.0110;21400 R000.0132;21445 R000.0113;21447 R000.0133;21499 R000.0114;21527 \
    R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04469 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -\
    1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20\
    725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 \
    -1;21539 -1;21540 -1;21552 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04470 R000.0144;17529 R000.0145;17595 R000.0091;17597 R000.0137;17638 R000.0092;20672 R000.012\
    2;20722 R000.0093;20724 R000.0123;20781 R000.0094;20673 R000.0146;20723 R000.0099;20725 R000.0\
    139;20782 R000.0100;21400 R000.0126;21445 R000.0101;21447 R000.0127;21499 R000.0102;20673 R000\
    .0147;20723 R000.0107;20725 R000.0141;20782 R000.0108;21400 R000.0130;21445 R000.0109;21447 R0\
    00.0131;21499 R000.0110;21401 R000.0148;21446 R000.0115;21448 R000.0143;21500 R000.0116;21527 \
    R000.0134;21539 R000.0117;21540 R000.0135;21552 R000.0118"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.DegreeTransfer.More.x4Mask511At3
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -\
    1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20\
    725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 \
    -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-13549) 67108864, degreeTerms% "04469 1;04470 -\
    1;17529 -1;17595 -1;17597 -1;17638 -1;20672 -1;20722 -1;20724 -1;20781 -1;20673 -2;20723 -2;20\
    725 -2;20782 -2;21400 -2;21445 -2;21447 -2;21499 -2;21401 -1;21446 -1;21448 -1;21500 -1;21527 \
    -1;21539 -1;21540 -1;21552 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (509169) 67108864, degreeTerms% "04474 1;04478 -\
    1;16121 -1;16136 -1;17599 -1;17640 -1;17610 -3;17647 -3;20733 -3;20791 -3;20741 -3;20799 -3;21\
    456 -3;21509 -3;21464 -1;21517 -1;21542 -1;21554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04478 P002.0881;16121 R000.0087;16136 R000.0088;17599 R000.0089;17640 R000.0090;17610 R000.009\
    1;17647 R000.0092;20733 R000.0093;20791 R000.0094;17610 R000.0095;17647 R000.0096;20733 R000.0\
    097;20791 R000.0098;20741 R000.0099;20799 R000.0100;21456 R000.0101;21509 R000.0102;17610 R000\
    .0103;17647 R000.0104;20733 R000.0105;20791 R000.0106;20741 R000.0107;20799 R000.0108;21456 R0\
    00.0109;21509 R000.0110;20741 R000.0111;20799 R000.0112;21456 R000.0113;21509 R000.0114;21464 \
    R000.0115;21517 R000.0116;21542 R000.0117;21554 R000.0118"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-720057) 67108864, degreeTerms% "04474 1;04477 \
    -1;16128 -1;16136 -1;17616 -1;17640 -1;17619 -3;17647 -3;20747 -3;20791 -3;20752 -3;20799 -3;2\
    1468 -3;21509 -3;21473 -1;21517 -1;21546 -1;21554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04477 P002.0881;16128 R000.0136;16136 R000.0088;17616 R000.0121;17640 R000.0090;17619 R000.013\
    7;17647 R000.0092;20747 R000.0123;20791 R000.0094;17619 R000.0138;17647 R000.0096;20747 R000.0\
    125;20791 R000.0098;20752 R000.0139;20799 R000.0100;21468 R000.0127;21509 R000.0102;17619 R000\
    .0140;17647 R000.0104;20747 R000.0129;20791 R000.0106;20752 R000.0141;20799 R000.0108;21468 R0\
    00.0131;21509 R000.0110;20752 R000.0142;20799 R000.0112;21468 R000.0133;21509 R000.0114;21473 \
    R000.0143;21517 R000.0116;21546 R000.0135;21554 R000.0118"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.More.x4Mask511At1
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (1081435) 67108864, degreeTerms% "04474 1;04476 \
    -1;17531 -1;17599 -1;17616 -1;17640 -1;20675 -3;20733 -3;20747 -3;20791 -3;21403 -3;21456 -3;2\
    1468 -3;21509 -3;21529 -1;21542 -1;21546 -1;21554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04476 P002.0881;17531 R000.0120;17599 R000.0089;17616 R000.0121;17640 R000.0090;20675 R000.012\
    2;20733 R000.0093;20747 R000.0123;20791 R000.0094;20675 R000.0124;20733 R000.0097;20747 R000.0\
    125;20791 R000.0098;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20675 R000\
    .0128;20733 R000.0105;20747 R000.0129;20791 R000.0106;21403 R000.0130;21456 R000.0109;21468 R0\
    00.0131;21509 R000.0110;21403 R000.0132;21456 R000.0113;21468 R000.0133;21509 R000.0114;21529 \
    R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03296


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04474 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;0447\
    5 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;2074\
    1 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;2151\
    7 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04475 R000.0144;17536 R000.0145;17610 R000.0091;17619 R000.0137;17647 R000.0092;20675 R000.012\
    2;20733 R000.0093;20747 R000.0123;20791 R000.0094;20683 R000.0146;20741 R000.0099;20752 R000.0\
    139;20799 R000.0100;21403 R000.0126;21456 R000.0101;21468 R000.0127;21509 R000.0102;20683 R000\
    .0147;20741 R000.0107;20752 R000.0141;20799 R000.0108;21403 R000.0130;21456 R000.0109;21468 R0\
    00.0131;21509 R000.0110;21411 R000.0148;21464 R000.0115;21473 R000.0143;21517 R000.0116;21529 \
    R000.0134;21542 R000.0117;21546 R000.0135;21554 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.More.x4Mask511At3
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;0447\
    5 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;2074\
    1 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;2151\
    7 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-70963) 16777216, degreeTerms% "04474 1;0447\
    5 -1;17536 -1;17610 -1;17619 -1;17647 -1;20675 -1;20733 -1;20747 -1;20791 -1;20683 -2;2074\
    1 -2;20752 -2;20799 -2;21403 -2;21456 -2;21468 -2;21509 -2;21411 -1;21464 -1;21473 -1;2151\
    7 -1;21529 -1;21542 -1;21546 -1;21554 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-207563) 16777216, degreeTerms% "04479 1;04483 -\
    1;16122 -1;16137 -1;17601 -2;17642 -2;20734 -1;20792 -1;17611 -2;17648 -2;20735 -4;20793 -4;21\
    457 -2;21510 -2;20742 -1;20800 -1;21458 -2;21511 -2;21543 -1;21555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04483 P002.0881;16122 R000.0087;16137 R000.0088;17601 R000.0089;17642 R000.0090;17601 R000.009\
    1;17642 R000.0092;20734 R000.0093;20792 R000.0094;17611 R000.0095;17648 R000.0096;20735 R000.0\
    097;20793 R000.0098;20735 R000.0099;20793 R000.0100;21457 R000.0101;21510 R000.0102;17611 R000\
    .0103;17648 R000.0104;20735 R000.0105;20793 R000.0106;20735 R000.0107;20793 R000.0108;21457 R0\
    00.0109;21510 R000.0110;20742 R000.0111;20800 R000.0112;21458 R000.0113;21511 R000.0114;21458 \
    R000.0115;21511 R000.0116;21543 R000.0117;21555 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-684521) 33554432, degreeTerms% "04479 1;04482 -\
    1;16129 -1;16137 -1;17617 -2;17642 -2;20748 -1;20792 -1;17620 -2;17648 -2;20749 -4;20793 -4;21\
    469 -2;21510 -2;20753 -1;20800 -1;21470 -2;21511 -2;21547 -1;21555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04482 P002.0881;16129 R000.0136;16137 R000.0088;17617 R000.0121;17642 R000.0090;17617 R000.013\
    7;17642 R000.0092;20748 R000.0123;20792 R000.0094;17620 R000.0138;17648 R000.0096;20749 R000.0\
    125;20793 R000.0098;20749 R000.0139;20793 R000.0100;21469 R000.0127;21510 R000.0102;17620 R000\
    .0140;17648 R000.0104;20749 R000.0129;20793 R000.0106;20749 R000.0141;20793 R000.0108;21469 R0\
    00.0131;21510 R000.0110;20753 R000.0142;20800 R000.0112;21470 R000.0133;21511 R000.0114;21470 \
    R000.0143;21511 R000.0116;21547 R000.0135;21555 R000.0118"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4Mask511At1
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;0448\
    1 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;2073\
    5 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;2151\
    1 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04481 R000.0149;17532 R000.0120;17601 R000.0089;17617 R000.0121;17642 R000.0090;20676 R000.012\
    2;20734 R000.0093;20748 R000.0123;20792 R000.0094;20677 R000.0124;20735 R000.0097;20749 R000.0\
    125;20793 R000.0098;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20677 R000\
    .0128;20735 R000.0105;20749 R000.0129;20793 R000.0106;21404 R000.0130;21457 R000.0109;21469 R0\
    00.0131;21510 R000.0110;21405 R000.0132;21458 R000.0113;21470 R000.0133;21511 R000.0114;21530 \
    R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
      witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (704981) 67108864, degreeTerms% "04479 1;0448\
    1 -1;17532 -1;17601 -1;17617 -1;17642 -1;20676 -1;20734 -1;20748 -1;20792 -1;20677 -2;2073\
    5 -2;20749 -2;20793 -2;21404 -2;21457 -2;21469 -2;21510 -2;21405 -1;21458 -1;21470 -1;2151\
    1 -1;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04479 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;0448\
    0 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;2145\
    7 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;2151\
    1 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04480 R000.0150;17537 R000.0151;17611 R000.0095;17620 R000.0138;17648 R000.0096;20677 R000.012\
    4;20735 R000.0097;20749 R000.0125;20793 R000.0098;20677 R000.0146;20735 R000.0099;20749 R000.0\
    139;20793 R000.0100;21404 R000.0126;21457 R000.0101;21469 R000.0127;21510 R000.0102;20684 R000\
    .0152;20742 R000.0111;20753 R000.0142;20800 R000.0112;21405 R000.0132;21458 R000.0113;21470 R0\
    00.0133;21511 R000.0114;21405 R000.0148;21458 R000.0115;21470 R000.0143;21511 R000.0116;21530 \
    R000.0134;21543 R000.0117;21547 R000.0135;21555 R000.0118"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4Mask511At4
      witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (118433) 67108864, degreeTerms% "04479 1;0448\
    0 -1;17537 -1;17611 -1;17620 -1;17648 -1;20677 -2;20735 -2;20749 -2;20793 -2;21404 -1;2145\
    7 -1;21469 -1;21510 -1;20684 -1;20742 -1;20753 -1;20800 -1;21405 -2;21458 -2;21470 -2;2151\
    1 -2;21530 -1;21543 -1;21547 -1;21555 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 -\
    1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;21\
    459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04487 R000.0086;16124 R000.0087;16138 R000.0088;17602 R000.0089;17643 R000.0090;17613 R000.009\
    1;17649 R000.0092;20736 R000.0093;20794 R000.0094;17613 R000.0095;17649 R000.0096;20736 R000.0\
    097;20794 R000.0098;20744 R000.0099;20801 R000.0100;21459 R000.0101;21512 R000.0102;17613 R000\
    .0103;17649 R000.0104;20736 R000.0105;20794 R000.0106;20744 R000.0107;20801 R000.0108;21459 R0\
    00.0109;21512 R000.0110;20744 R000.0111;20801 R000.0112;21459 R000.0113;21512 R000.0114;21466 \
    R000.0115;21518 R000.0116;21544 R000.0117;21556 R000.0118"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-262371) 67108864, degreeTerms% "04484 1;04487 \
    -1;16124 -1;16138 -1;17602 -1;17643 -1;17613 -3;17649 -3;20736 -3;20794 -3;20744 -3;20801 -3;2\
    1459 -3;21512 -3;21466 -1;21518 -1;21544 -1;21556 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-234551) 67108864, degreeTerms% "04484 1;04486 \
    -1;17533 -1;17602 -2;17643 -1;20678 -3;20736 -6;20794 -3;21406 -3;21459 -6;21512 -3;21531 -1;2\
    1544 -2;21556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04486 P002.0881;17533 R000.0120;17602 R000.0089;17602 R000.0121;17643 R000.0090;20678 R000.012\
    2;20736 R000.0093;20736 R000.0123;20794 R000.0094;20678 R000.0124;20736 R000.0097;20736 R000.0\
    125;20794 R000.0098;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20678 R000\
    .0128;20736 R000.0105;20736 R000.0129;20794 R000.0106;21406 R000.0130;21459 R000.0109;21459 R0\
    00.0131;21512 R000.0110;21406 R000.0132;21459 R000.0113;21459 R000.0133;21512 R000.0114;21531 \
    R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04484 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 \
    -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;2\
    1459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04485 R000.0144;17538 R000.0145;17613 R000.0091;17613 R000.0137;17649 R000.0092;20678 R000.012\
    2;20736 R000.0093;20736 R000.0123;20794 R000.0094;20685 R000.0146;20744 R000.0099;20744 R000.0\
    139;20801 R000.0100;21406 R000.0126;21459 R000.0101;21459 R000.0127;21512 R000.0102;20685 R000\
    .0147;20744 R000.0107;20744 R000.0141;20801 R000.0108;21406 R000.0130;21459 R000.0109;21459 R0\
    00.0131;21512 R000.0110;21412 R000.0148;21466 R000.0115;21466 R000.0143;21518 R000.0116;21531 \
    R000.0134;21544 R000.0117;21544 R000.0135;21556 R000.0118"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.More.x4Mask511At3
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 \
    -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;2\
    1459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-166131) 16777216, degreeTerms% "04484 1;04485 \
    -1;17538 -1;17613 -2;17649 -1;20678 -1;20736 -2;20794 -1;20685 -2;20744 -4;20801 -2;21406 -2;2\
    1459 -4;21512 -2;21412 -1;21466 -2;21518 -1;21531 -1;21544 -2;21556 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;0449\
    1 -1;16125 -1;16139 -1;17603 -1;17645 -2;17612 -1;20737 -1;20795 -1;17614 -2;17650 -2;2073\
    8 -2;20796 -4;20743 -2;21460 -2;21513 -2;20745 -1;20802 -1;21461 -1;21514 -2;21465 -1;2154\
    5 -1;21557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.009\
    1;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0\
    097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000\
    .0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R0\
    00.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 \
    R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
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

end EN.Certificate.ReplayDegreeRows.Rows03296
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03312


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (124915) 8388608, degreeTerms% "04488 1;04491 -1;\
    16125 -1;16139 -1;17612 -1;17645 -2;17603 -1;20737 -1;20795 -1;17614 -2;17650 -2;20743 -2;2079\
    6 -4;20738 -2;21460 -2;21513 -2;20745 -1;20802 -1;21465 -1;21514 -2;21461 -1;21545 -1;21557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04491 R000.0153;16125 R000.0087;16139 R000.0088;17603 R000.0089;17645 R000.0090;17612 R000.009\
    1;17645 R000.0154;20737 R000.0093;20795 R000.0094;17614 R000.0095;17650 R000.0096;20738 R000.0\
    097;20796 R000.0098;20743 R000.0099;20796 R000.0155;21460 R000.0101;21513 R000.0102;17614 R000\
    .0103;17650 R000.0104;20738 R000.0105;20796 R000.0106;20743 R000.0107;20796 R000.0156;21460 R0\
    00.0109;21513 R000.0110;20745 R000.0111;20802 R000.0112;21461 R000.0113;21514 R000.0114;21465 \
    R000.0115;21514 R000.0157;21545 R000.0117;21557 R000.0118"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4Mask511At0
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;\
    17534 -1;17603 -1;17612 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20738 -2;20743 -2;2079\
    6 -2;21407 -2;21460 -4;21513 -2;21408 -1;21461 -1;21465 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.012\
    2;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0\
    125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000\
    .0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R0\
    00.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 \
    R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-28855) 4194304, degreeTerms% "04488 1;04490 -1;\
    17534 -1;17612 -1;17603 -1;17645 -1;20679 -1;20737 -2;20795 -1;20680 -2;20743 -2;20738 -2;2079\
    6 -2;21407 -2;21460 -4;21513 -2;21408 -1;21465 -1;21461 -1;21514 -1;21532 -1;21545 -2;21557 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04490 R000.0153;17534 R000.0120;17603 R000.0089;17612 R000.0121;17645 R000.0090;20679 R000.012\
    2;20737 R000.0093;20737 R000.0158;20795 R000.0094;20680 R000.0124;20738 R000.0097;20743 R000.0\
    125;20796 R000.0098;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20680 R000\
    .0128;20738 R000.0105;20743 R000.0129;20796 R000.0106;21407 R000.0130;21460 R000.0109;21460 R0\
    00.0160;21513 R000.0110;21408 R000.0132;21461 R000.0113;21465 R000.0133;21514 R000.0114;21532 \
    R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4Mask511At2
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
  DegreeReuse.fromVerified 4 ⟨511, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04488 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;0448\
    9 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;2151\
    3 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;2155\
    7 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04489 R000.0150;17539 R000.0151;17614 R000.0095;17614 R000.0162;17650 R000.0096;20680 R000.012\
    4;20738 R000.0097;20743 R000.0125;20796 R000.0098;20680 R000.0163;20743 R000.0099;20738 R000.0\
    139;20796 R000.0155;21407 R000.0126;21460 R000.0101;21460 R000.0159;21513 R000.0102;20686 R000\
    .0152;20745 R000.0111;20745 R000.0164;20802 R000.0112;21408 R000.0132;21461 R000.0113;21465 R0\
    00.0133;21514 R000.0114;21408 R000.0165;21465 R000.0115;21461 R000.0143;21514 R000.0157;21532 \
    R000.0134;21545 R000.0117;21545 R000.0161;21557 R000.0118"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.DegreeTransfer.More.x4Mask511At4
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-111139) 2097152, degreeTerms% "04488 1;0448\
    9 -1;17539 -1;17614 -2;17650 -1;20680 -2;20738 -2;20743 -2;20796 -2;21407 -1;21460 -2;2151\
    3 -1;20686 -1;20745 -2;20802 -1;21408 -2;21461 -2;21465 -2;21514 -2;21532 -1;21545 -2;2155\
    7 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2501361) 33554432, degreeTerms% "00400 1;00401 \
    -1;01847 -1;02430 -1;02625 -2;02929 -2;03220 -1;03466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00401 P001.0481;01847 P001.0537;02430 P001.0577;02625 P001.0573;02929 P001.0528;02625 P001.053\
    6;02929 P001.0570;03220 P001.0534;03466 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-362779) 67108864, degreeTerms% "00400 1;00413 -\
    1;00946 -1;02430 -1;01622 -2;02929 -2;02363 -1;03466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00413 P001.0481;00946 P001.0523;01622 P001.0524;01622 P001.0525;02363 P001.0526;02430 P001.057\
    7;02929 P001.0528;02929 P001.0570;03466 P001.0530"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00400 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -\
    1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00404 P001.0571;01240 P001.0572;01622 P001.0524;02151 P001.0532;02363 P001.0526;02625 P001.057\
    3;02929 P001.0528;03220 P001.0534;03466 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (1290585) 67108864, degreeTerms% "00400 1;00404 -\
    1;01240 -1;02625 -1;01622 -1;02929 -1;02151 -1;03220 -1;02363 -1;03466 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1639277) 67108864, degreeTerms% "01843 1;01847 \
    -1;04496 -1;06074 -1;06213 -2;08662 -2;09093 -1;12024 -1;12321 -1;12376 -1;12547 -2;12674 -2;1\
    2964 -1;13323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01847 P002.0921;04496 P002.0922;06074 P002.0923;06213 P002.0924;08662 P002.0925;06213 P002.092\
    6;08662 P002.0927;09093 P002.0928;12024 P002.0929;12321 P002.0955;12376 P002.0931;12547 P002.0\
    932;12674 P002.0933;12547 P002.0934;12674 P002.0935;12964 P002.0936;13323 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-911541) 33554432, degreeTerms% "01843 1;01846 \
    -1;04755 -1;06074 -1;07132 -2;08662 -2;11947 -1;12024 -1;07248 -1;12376 -1;09906 -2;12674 -2;1\
    3106 -1;13323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01846 P002.0921;04755 P002.0938;06074 P002.0923;07132 P002.0939;08662 P002.0925;07132 P002.094\
    0;08662 P002.0927;11947 P002.0941;12024 P002.0929;07248 P002.0942;12376 P002.0931;09906 P002.0\
    943;12674 P002.0933;09906 P002.0944;12674 P002.0935;13106 P002.0945;13323 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -\
    1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09\
    906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01845 P002.0946;05176 P002.0947;06213 P002.0924;07132 P002.0939;08662 P002.0925;08543 P002.094\
    8;09093 P002.0928;11947 P002.0941;12024 P002.0929;09536 P002.0949;12547 P002.0932;09906 P002.0\
    943;12674 P002.0933;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-166877) 8388608, degreeTerms% "01843 1;01845 -\
    1;05176 -1;06213 -1;07132 -1;08662 -1;08543 -1;09093 -1;11947 -1;12024 -1;09536 -1;12547 -1;09\
    906 -1;12674 -1;12797 -1;12964 -1;13106 -1;13323 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01843 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-2488825) 67108864, degreeTerms% "01843 1;0\
    1844 -1;06053 -1;12321 -1;07248 -1;12376 -1;09536 -2;12547 -2;09906 -2;12674 -2;12797 -1;1\
    2964 -1;13106 -1;13323 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01844 P002.0921;06053 P002.0951;12321 P002.0955;07248 P002.0942;12376 P002.0931;09536 P002.094\
    9;12547 P002.0932;09906 P002.0943;12674 P002.0933;09536 P002.0952;12547 P002.0934;09906 P002.0\
    944;12674 P002.0935;12797 P002.0950;12964 P002.0936;13106 P002.0945;13323 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-71849) 33554432, degreeTerms% "04492 1;04496 -\
    1;16140 -1;16527 -1;16550 -2;17786 -2;17851 -1;21572 -1;21692 -2;22116 -2;22190 -4;22764 -4;22\
    924 -2;23289 -2;23507 -1;23632 -1;23671 -2;23760 -2;23825 -1;23901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04496 P002.0922;16140 R000.0166;16527 R000.0167;16550 R000.0168;17786 R000.0169;16550 R000.017\
    0;17786 R000.0171;17851 R000.0172;21572 R000.0173;21692 R000.0174;22116 R000.0175;22190 R000.0\
    176;22764 R000.0177;22190 R000.0178;22764 R000.0179;22924 R000.0180;23289 R000.0181;21692 R000\
    .0182;22116 R000.0183;22190 R000.0184;22764 R000.0185;22190 R000.0186;22764 R000.0187;22924 R0\
    00.0188;23289 R000.0189;23507 R000.0190;23632 R000.0191;23671 R000.0192;23760 R000.0193;23671 \
    R000.0194;23760 R000.0195;23825 R000.0196;23901 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-38045) 524288, degreeTerms% "04492 1;04495 -1;\
    16398 -1;16527 -1;17732 -2;17786 -2;21558 -1;21572 -1;22079 -2;22116 -2;22709 -4;22764 -4;2324\
    1 -2;23289 -2;23611 -1;23632 -1;23712 -2;23760 -2;23859 -1;23901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04495 P002.0922;16398 R000.0198;16527 R000.0167;17732 R000.0199;17786 R000.0169;17732 R000.020\
    0;17786 R000.0171;21558 R000.0201;21572 R000.0173;22079 R000.0202;22116 R000.0175;22709 R000.0\
    203;22764 R000.0177;22709 R000.0204;22764 R000.0179;23241 R000.0205;23289 R000.0181;22079 R000\
    .0206;22116 R000.0183;22709 R000.0207;22764 R000.0185;22709 R000.0208;22764 R000.0187;23241 R0\
    00.0209;23289 R000.0189;23611 R000.0210;23632 R000.0191;23712 R000.0211;23760 R000.0193;23712 \
    R000.0212;23760 R000.0195;23859 R000.0213;23901 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03312
end
end
end

/- ENReplay.Batches.Degree.B0052 -/
section
/- ENReplay.Batches.Degree.B0052 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03328


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -\
    1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22\
    709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 \
    -1;23825 -1;23859 -1;23901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04494 R000.0214;16415 R000.0215;16550 R000.0168;17732 R000.0199;17786 R000.0169;17767 R000.021\
    6;17851 R000.0172;21558 R000.0201;21572 R000.0173;22145 R000.0217;22190 R000.0176;22709 R000.0\
    203;22764 R000.0177;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;22145 R000\
    .0219;22190 R000.0184;22709 R000.0207;22764 R000.0185;22885 R000.0220;22924 R000.0188;23241 R0\
    00.0209;23289 R000.0189;23648 R000.0221;23671 R000.0192;23712 R000.0211;23760 R000.0193;23791 \
    R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-100003) 67108864, degreeTerms% "04492 1;04494 -\
    1;16415 -1;16550 -1;17732 -1;17786 -1;17767 -1;17851 -1;21558 -1;21572 -1;22145 -2;22190 -2;22\
    709 -2;22764 -2;22885 -2;22924 -2;23241 -2;23289 -2;23648 -1;23671 -1;23712 -1;23760 -1;23791 \
    -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04492 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -\
    1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23\
    241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 \
    -1;23825 -1;23859 -1;23901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04493 R000.0223;21627 R000.0224;21692 R000.0174;22079 R000.0202;22116 R000.0175;22145 R000.021\
    7;22190 R000.0176;22709 R000.0203;22764 R000.0177;22145 R000.0225;22190 R000.0178;22709 R000.0\
    204;22764 R000.0179;22885 R000.0218;22924 R000.0180;23241 R000.0205;23289 R000.0181;23482 R000\
    .0226;23507 R000.0190;23611 R000.0210;23632 R000.0191;23648 R000.0221;23671 R000.0192;23712 R0\
    00.0211;23760 R000.0193;23648 R000.0227;23671 R000.0194;23712 R000.0212;23760 R000.0195;23791 \
    R000.0222;23825 R000.0196;23859 R000.0213;23901 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-290631) 33554432, degreeTerms% "04492 1;04493 -\
    1;21627 -1;21692 -1;22079 -1;22116 -1;22145 -2;22190 -2;22709 -2;22764 -2;22885 -1;22924 -1;23\
    241 -1;23289 -1;23482 -1;23507 -1;23611 -1;23632 -1;23648 -2;23671 -2;23712 -2;23760 -2;23791 \
    -1;23825 -1;23859 -1;23901 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2503729) 67108864, degreeTerms% "01859 1;01863 \
    -1;04502 -1;06086 -1;06227 -2;08676 -2;09104 -1;12035 -1;12297 -1;12399 -1;12555 -2;12706 -2;1\
    2970 -1;13329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01863 P002.0921;04502 P002.0922;06086 P002.0923;06227 P002.0924;08676 P002.0925;06227 P002.092\
    6;08676 P002.0927;09104 P002.0928;12035 P002.0929;12297 P002.0930;12399 P002.0931;12555 P002.0\
    953;12706 P002.0933;12555 P002.0954;12706 P002.0935;12970 P002.0936;13329 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1464291) 33554432, degreeTerms% "01859 1;01862 \
    -1;04774 -1;06086 -1;07152 -2;08676 -2;11952 -1;12035 -1;07259 -1;12399 -1;09941 -2;12706 -2;1\
    3116 -1;13329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01862 P002.0921;04774 P002.0938;06086 P002.0923;07152 P002.0939;08676 P002.0925;07152 P002.094\
    0;08676 P002.0927;11952 P002.0941;12035 P002.0929;07259 P002.0942;12399 P002.0931;09941 P002.0\
    943;12706 P002.0933;09941 P002.0944;12706 P002.0935;13116 P002.0945;13329 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;0186\
    1 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;1255\
    5 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01861 P002.0946;05183 P002.0947;06227 P002.0924;07152 P002.0939;08676 P002.0925;08549 P002.094\
    8;09104 P002.0928;11952 P002.0941;12035 P002.0929;09569 P002.0949;12555 P002.0953;09941 P002.0\
    943;12706 P002.0933;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-148057) 4194304, degreeTerms% "01859 1;0186\
    1 -1;05183 -1;06227 -1;07152 -1;08676 -1;08549 -1;09104 -1;11952 -1;12035 -1;09569 -1;1255\
    5 -1;09941 -1;12706 -1;12807 -1;12970 -1;13116 -1;13329 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01859 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5635649) 67108864, degreeTerms% "01859 1;01860 \
    -1;05989 -1;12297 -1;07259 -1;12399 -1;09569 -2;12555 -2;09941 -2;12706 -2;12807 -1;12970 -1;1\
    3116 -1;13329 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01860 P002.0921;05989 P002.0951;12297 P002.0930;07259 P002.0942;12399 P002.0931;09569 P002.094\
    9;12555 P002.0953;09941 P002.0943;12706 P002.0933;09569 P002.0952;12555 P002.0954;09941 P002.0\
    944;12706 P002.0935;12807 P002.0950;12970 P002.0936;13116 P002.0945;13329 P002.0937"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-934863) 67108864, degreeTerms% "04497 1;04502 -\
    1;16141 -1;16529 -1;16552 -2;17788 -2;17853 -1;21574 -1;21686 -1;22117 -1;22191 -2;22765 -2;22\
    925 -1;23290 -1;21693 -1;22118 -1;22192 -2;22766 -2;22926 -1;23291 -1;23508 -1;23633 -1;23672 \
    -2;23761 -2;23826 -1;23902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04502 P002.0922;16141 R000.0166;16529 R000.0167;16552 R000.0168;17788 R000.0169;16552 R000.017\
    0;17788 R000.0171;17853 R000.0172;21574 R000.0173;21686 R000.0174;22117 R000.0175;22191 R000.0\
    176;22765 R000.0177;22191 R000.0178;22765 R000.0179;22925 R000.0180;23290 R000.0181;21693 R000\
    .0182;22118 R000.0183;22192 R000.0184;22766 R000.0185;22192 R000.0186;22766 R000.0187;22926 R0\
    00.0188;23291 R000.0189;23508 R000.0190;23633 R000.0191;23672 R000.0192;23761 R000.0193;23672 \
    R000.0194;23761 R000.0195;23826 R000.0196;23902 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-736065) 33554432, degreeTerms% "04497 1;04501 \
    -1;16399 -1;16529 -1;17733 -2;17788 -2;21559 -1;21574 -1;22080 -1;22117 -1;22710 -2;22765 -2;2\
    3242 -1;23290 -1;22081 -1;22118 -1;22711 -2;22766 -2;23243 -1;23291 -1;23612 -1;23633 -1;2371\
    3 -2;23761 -2;23860 -1;23902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04501 P002.0922;16399 R000.0198;16529 R000.0167;17733 R000.0199;17788 R000.0169;17733 R000.020\
    0;17788 R000.0171;21559 R000.0201;21574 R000.0173;22080 R000.0202;22117 R000.0175;22710 R000.0\
    203;22765 R000.0177;22710 R000.0204;22765 R000.0179;23242 R000.0205;23290 R000.0181;22081 R000\
    .0206;22118 R000.0183;22711 R000.0207;22766 R000.0185;22711 R000.0208;22766 R000.0187;23243 R0\
    00.0209;23291 R000.0189;23612 R000.0210;23633 R000.0191;23713 R000.0211;23761 R000.0193;23713 \
    R000.0212;23761 R000.0195;23860 R000.0213;23902 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04\
    500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22\
    191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22\
    766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23\
    826 -1;23860 -1;23902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04500 R000.0214;16416 R000.0215;16552 R000.0168;17733 R000.0199;17788 R000.0169;17768 R000.021\
    6;17853 R000.0172;21559 R000.0201;21574 R000.0173;22146 R000.0217;22191 R000.0176;22710 R000.0\
    203;22765 R000.0177;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;22147 R000\
    .0219;22192 R000.0184;22711 R000.0207;22766 R000.0185;22887 R000.0220;22926 R000.0188;23243 R0\
    00.0209;23291 R000.0189;23649 R000.0221;23672 R000.0192;23713 R000.0211;23761 R000.0193;23792 \
    R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-440785) 33554432, degreeTerms% "04497 1;04\
    500 -1;16416 -1;16552 -1;17733 -1;17788 -1;17768 -1;17853 -1;21559 -1;21574 -1;22146 -1;22\
    191 -1;22710 -1;22765 -1;22886 -1;22925 -1;23242 -1;23290 -1;22147 -1;22192 -1;22711 -1;22\
    766 -1;22887 -1;22926 -1;23243 -1;23291 -1;23649 -1;23672 -1;23713 -1;23761 -1;23792 -1;23\
    826 -1;23860 -1;23902 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1103991) 67108864, degreeTerms% "04497 1;04499 \
    -1;21622 -1;21686 -1;22080 -1;22117 -1;22146 -2;22191 -2;22710 -2;22765 -2;22886 -1;22925 -1;2\
    3242 -1;23290 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;2379\
    2 -1;23826 -1;23860 -1;23902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04499 P002.0922;21622 R000.0224;21686 R000.0174;22080 R000.0202;22117 R000.0175;22146 R000.021\
    7;22191 R000.0176;22710 R000.0203;22765 R000.0177;22146 R000.0225;22191 R000.0178;22710 R000.0\
    204;22765 R000.0179;22886 R000.0218;22925 R000.0180;23242 R000.0205;23290 R000.0181;23483 R000\
    .0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R0\
    00.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 \
    R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04497 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-145113) 33554432, degreeTerms% "04497 1;04498 \
    -1;21628 -1;21693 -1;22081 -1;22118 -1;22147 -2;22192 -2;22711 -2;22766 -2;22887 -1;22926 -1;2\
    3243 -1;23291 -1;23483 -1;23508 -1;23612 -1;23633 -1;23649 -2;23672 -2;23713 -2;23761 -2;2379\
    2 -1;23826 -1;23860 -1;23902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04498 P002.0922;21628 R000.0228;21693 R000.0182;22081 R000.0206;22118 R000.0183;22147 R000.021\
    9;22192 R000.0184;22711 R000.0207;22766 R000.0185;22147 R000.0229;22192 R000.0186;22711 R000.0\
    208;22766 R000.0187;22887 R000.0220;22926 R000.0188;23243 R000.0209;23291 R000.0189;23483 R000\
    .0226;23508 R000.0190;23612 R000.0210;23633 R000.0191;23649 R000.0221;23672 R000.0192;23713 R0\
    00.0211;23761 R000.0193;23649 R000.0227;23672 R000.0194;23713 R000.0212;23761 R000.0195;23792 \
    R000.0222;23826 R000.0196;23860 R000.0213;23902 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.DegreeTransfer.More.x4Mask633At5
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-1774703) 67108864, degreeTerms% "00330 1;0033\
    1 -1;01884 -1;02443 -1;02570 -1;02824 -1;02646 -1;02947 -1;03128 -1;03374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00331 P001.0481;01884 P001.0537;02443 P001.0527;02570 P001.0573;02824 P001.0528;02646 P001.053\
    6;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03344


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (168401) 33554432, degreeTerms% "00330 1;0035\
    0 -1;00909 -1;02443 -1;01485 -1;02824 -1;01559 -1;02947 -1;02310 -1;03374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00350 P001.0481;00909 P001.0523;01485 P001.0524;01559 P001.0525;02310 P001.0526;02443 P001.052\
    7;02824 P001.0528;02947 P001.0529;03374 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (681423) 67108864, degreeTerms% "00330 1;0034\
    0 -1;01143 -1;02570 -1;01485 -1;02824 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00340 P001.0481;01143 P001.0572;01485 P001.0524;02067 P001.0532;02310 P001.0526;02570 P001.057\
    3;02824 P001.0528;03128 P001.0534;03374 P001.0530"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00330 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-134685) 33554432, degreeTerms% "00330 1;00334 -\
    1;01185 -1;02646 -1;01559 -1;02947 -1;02067 -1;03128 -1;02310 -1;03374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00334 P001.0481;01185 P001.0535;01559 P001.0525;02067 P001.0532;02310 P001.0526;02646 P001.053\
    6;02947 P001.0529;03128 P001.0534;03374 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (33077) 2097152, degreeTerms% "01879 1;01884 -1;0\
    4508 -1;06093 -1;06234 -1;08683 -1;06255 -1;08697 -1;09117 -1;12048 -1;12295 -1;12345 -1;1252\
    4 -1;12603 -1;12552 -1;12681 -1;12977 -1;13336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01884 P002.0921;04508 P002.0922;06093 P002.0923;06234 P002.0924;08683 P002.0925;06255 P002.092\
    6;08697 P002.0927;09117 P002.0928;12048 P002.0929;12295 P002.0955;12345 P002.0931;12524 P002.0\
    932;12603 P002.0933;12552 P002.0934;12681 P002.0935;12977 P002.0936;13336 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1155081) 67108864, degreeTerms% "01879 1;01883 \
    -1;04762 -1;06093 -1;07106 -1;08683 -1;07139 -1;08697 -1;11958 -1;12048 -1;07228 -1;12345 -1;0\
    9815 -1;12603 -1;09913 -1;12681 -1;13069 -1;13336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01883 P002.0921;04762 P002.0938;06093 P002.0923;07106 P002.0939;08683 P002.0925;07139 P002.094\
    0;08697 P002.0927;11958 P002.0941;12048 P002.0929;07228 P002.0942;12345 P002.0931;09815 P002.0\
    943;12603 P002.0933;09913 P002.0944;12681 P002.0935;13069 P002.0945;13336 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-971825) 33554432, degreeTerms% "01879 1;01882 -\
    1;05092 -1;06234 -1;07106 -1;08683 -1;08562 -1;09117 -1;11958 -1;12048 -1;09515 -1;12524 -1;09\
    815 -1;12603 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01882 P002.0921;05092 P002.0947;06234 P002.0924;07106 P002.0939;08683 P002.0925;08562 P002.094\
    8;09117 P002.0928;11958 P002.0941;12048 P002.0929;09515 P002.0949;12524 P002.0932;09815 P002.0\
    943;12603 P002.0933;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-220573) 8388608, degreeTerms% "01879 1;0188\
    1 -1;05190 -1;06255 -1;07139 -1;08697 -1;08562 -1;09117 -1;11958 -1;12048 -1;09543 -1;1255\
    2 -1;09913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01881 P002.0921;05190 P002.0956;06255 P002.0926;07139 P002.0940;08697 P002.0927;08562 P002.094\
    8;09117 P002.0928;11958 P002.0941;12048 P002.0929;09543 P002.0952;12552 P002.0934;09913 P002.0\
    944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01879 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1856875) 67108864, degreeTerms% "01879 1;01880 \
    -1;06039 -1;12295 -1;07228 -1;12345 -1;09515 -1;12524 -1;09815 -1;12603 -1;09543 -1;12552 -1;0\
    9913 -1;12681 -1;12760 -1;12977 -1;13069 -1;13336 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01880 P002.0921;06039 P002.0951;12295 P002.0955;07228 P002.0942;12345 P002.0931;09515 P002.094\
    9;12524 P002.0932;09815 P002.0943;12603 P002.0933;09543 P002.0952;12552 P002.0934;09913 P002.0\
    944;12681 P002.0935;12760 P002.0950;12977 P002.0936;13069 P002.0945;13336 P002.0937"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (3181679) 67108864, degreeTerms% "04503 1;04508 -\
    1;16142 -1;16530 -1;16553 -1;17789 -1;16556 -1;17791 -1;17855 -1;21576 -1;21695 -2;22121 -2;22\
    195 -2;22770 -2;22197 -2;22771 -2;22930 -2;23295 -2;23510 -1;23636 -1;23675 -1;23762 -1;23677 \
    -1;23763 -1;23827 -1;23903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04508 P002.0922;16142 R000.0166;16530 R000.0167;16553 R000.0168;17789 R000.0169;16556 R000.017\
    0;17791 R000.0171;17855 R000.0172;21576 R000.0173;21695 R000.0174;22121 R000.0175;22195 R000.0\
    176;22770 R000.0177;22197 R000.0178;22771 R000.0179;22930 R000.0180;23295 R000.0181;21695 R000\
    .0182;22121 R000.0183;22195 R000.0184;22770 R000.0185;22197 R000.0186;22771 R000.0187;22930 R0\
    00.0188;23295 R000.0189;23510 R000.0190;23636 R000.0191;23675 R000.0192;23762 R000.0193;23677 \
    R000.0194;23763 R000.0195;23827 R000.0196;23903 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1598821) 67108864, degreeTerms% "04503 1;04507 \
    -1;16400 -1;16530 -1;17734 -1;17789 -1;17735 -1;17791 -1;21560 -1;21576 -1;22084 -2;22121 -2;2\
    2715 -2;22770 -2;22716 -2;22771 -2;23247 -2;23295 -2;23615 -1;23636 -1;23714 -1;23762 -1;2371\
    5 -1;23763 -1;23861 -1;23903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04507 P002.0922;16400 R000.0198;16530 R000.0167;17734 R000.0199;17789 R000.0169;17735 R000.020\
    0;17791 R000.0171;21560 R000.0201;21576 R000.0173;22084 R000.0202;22121 R000.0175;22715 R000.0\
    203;22770 R000.0177;22716 R000.0204;22771 R000.0179;23247 R000.0205;23295 R000.0181;22084 R000\
    .0206;22121 R000.0183;22715 R000.0207;22770 R000.0185;22716 R000.0208;22771 R000.0187;23247 R0\
    00.0209;23295 R000.0189;23615 R000.0210;23636 R000.0191;23714 R000.0211;23762 R000.0193;23715 \
    R000.0212;23763 R000.0195;23861 R000.0213;23903 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-163443) 8388608, degreeTerms% "04503 1;04506 -\
    1;16417 -1;16553 -1;17734 -1;17789 -1;17770 -1;17855 -1;21560 -1;21576 -1;22150 -2;22195 -2;22\
    715 -2;22770 -2;22891 -2;22930 -2;23247 -2;23295 -2;23652 -1;23675 -1;23714 -1;23762 -1;23793 \
    -1;23827 -1;23861 -1;23903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04506 P002.0922;16417 R000.0215;16553 R000.0168;17734 R000.0199;17789 R000.0169;17770 R000.021\
    6;17855 R000.0172;21560 R000.0201;21576 R000.0173;22150 R000.0217;22195 R000.0176;22715 R000.0\
    203;22770 R000.0177;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22150 R000\
    .0219;22195 R000.0184;22715 R000.0207;22770 R000.0185;22891 R000.0220;22930 R000.0188;23247 R0\
    00.0209;23295 R000.0189;23652 R000.0221;23675 R000.0192;23714 R000.0211;23762 R000.0193;23793 \
    R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-351263) 67108864, degreeTerms% "04503 1;04505 \
    -1;16420 -1;16556 -1;17735 -1;17791 -1;17770 -1;17855 -1;21560 -1;21576 -1;22152 -2;22197 -2;2\
    2716 -2;22771 -2;22891 -2;22930 -2;23247 -2;23295 -2;23654 -1;23677 -1;23715 -1;23763 -1;2379\
    3 -1;23827 -1;23861 -1;23903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04505 P002.0922;16420 R000.0230;16556 R000.0170;17735 R000.0200;17791 R000.0171;17770 R000.021\
    6;17855 R000.0172;21560 R000.0201;21576 R000.0173;22152 R000.0225;22197 R000.0178;22716 R000.0\
    204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;22152 R000\
    .0229;22197 R000.0186;22716 R000.0208;22771 R000.0187;22891 R000.0220;22930 R000.0188;23247 R0\
    00.0209;23295 R000.0189;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 \
    R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.DegreeTransfer.More.x4Mask633At3
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04503 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04\
    504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22\
    197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23\
    636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23\
    827 -1;23861 -1;23903 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04504 R000.0223;21630 R000.0224;21695 R000.0174;22084 R000.0202;22121 R000.0175;22150 R000.021\
    7;22195 R000.0176;22715 R000.0203;22770 R000.0177;22152 R000.0225;22197 R000.0178;22716 R000.0\
    204;22771 R000.0179;22891 R000.0218;22930 R000.0180;23247 R000.0205;23295 R000.0181;23485 R000\
    .0226;23510 R000.0190;23615 R000.0210;23636 R000.0191;23652 R000.0221;23675 R000.0192;23714 R0\
    00.0211;23762 R000.0193;23654 R000.0227;23677 R000.0194;23715 R000.0212;23763 R000.0195;23793 \
    R000.0222;23827 R000.0196;23861 R000.0213;23903 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-879895) 33554432, degreeTerms% "04503 1;04\
    504 -1;21630 -1;21695 -1;22084 -1;22121 -1;22150 -1;22195 -1;22715 -1;22770 -1;22152 -1;22\
    197 -1;22716 -1;22771 -1;22891 -1;22930 -1;23247 -1;23295 -1;23485 -1;23510 -1;23615 -1;23\
    636 -1;23652 -1;23675 -1;23714 -1;23762 -1;23654 -1;23677 -1;23715 -1;23763 -1;23793 -1;23\
    827 -1;23861 -1;23903 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-59555) 33554432, degreeTerms% "00424 1;00425 -\
    1;01900 -1;02487 -1;02680 -2;02984 -2;03248 -1;03494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00425 P001.0481;01900 P001.0537;02487 P001.0577;02680 P001.0573;02984 P001.0528;02680 P001.053\
    6;02984 P001.0570;03248 P001.0534;03494 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (2869) 262144, degreeTerms% "00424 1;00437 -1;00\
    974 -1;02487 -1;01638 -2;02984 -2;02374 -1;03494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00437 P001.0481;00974 P001.0523;01638 P001.0524;01638 P001.0525;02374 P001.0526;02487 P001.057\
    7;02984 P001.0528;02984 P001.0570;03494 P001.0530"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03360


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00424 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -\
    1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00428 P001.0571;01222 P001.0531;01638 P001.0524;02167 P001.0532;02374 P001.0526;02680 P001.057\
    3;02984 P001.0528;03248 P001.0534;03494 P001.0530"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (2694389) 67108864, degreeTerms% "00424 1;00428 -\
    1;01222 -1;02680 -1;01638 -1;02984 -1;02167 -1;03248 -1;02374 -1;03494 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-4575327) 67108864, degreeTerms% "01896 1;01900 \
    -1;04513 -1;06105 -1;06241 -2;08711 -2;09110 -1;12061 -1;12325 -1;12387 -1;12562 -2;12692 -2;1\
    2983 -1;13342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01900 P002.0921;04513 P002.0922;06105 P002.0923;06241 P002.0924;08711 P002.0925;06241 P002.092\
    6;08711 P002.0927;09110 P002.0928;12061 P002.0929;12325 P002.0955;12387 P002.0931;12562 P002.0\
    932;12692 P002.0933;12562 P002.0934;12692 P002.0935;12983 P002.0936;13342 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-176425) 8388608, degreeTerms% "01896 1;0189\
    9 -1;04780 -1;06105 -1;07146 -2;08711 -2;11964 -1;12061 -1;07271 -1;12387 -1;09927 -2;1269\
    2 -2;13122 -1;13342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01899 P002.0921;04780 P002.0938;06105 P002.0923;07146 P002.0939;08711 P002.0925;07146 P002.094\
    0;08711 P002.0927;11964 P002.0941;12061 P002.0929;07271 P002.0942;12387 P002.0931;09927 P002.0\
    943;12692 P002.0933;09927 P002.0944;12692 P002.0935;13122 P002.0945;13342 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;\
    05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;0992\
    7 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01898 P002.0946;05127 P002.0947;06241 P002.0924;07146 P002.0939;08711 P002.0925;08555 P002.094\
    8;09110 P002.0928;11964 P002.0941;12061 P002.0929;09555 P002.0949;12562 P002.0932;09927 P002.0\
    943;12692 P002.0933;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-40193) 8388608, degreeTerms% "01896 1;01898 -1;\
    05127 -1;06241 -1;07146 -1;08711 -1;08555 -1;09110 -1;11964 -1;12061 -1;09555 -1;12562 -1;0992\
    7 -1;12692 -1;12813 -1;12983 -1;13122 -1;13342 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01896 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-2746689) 67108864, degreeTerms% "01896 1;01897 \
    -1;06059 -1;12325 -1;07271 -1;12387 -1;09555 -2;12562 -2;09927 -2;12692 -2;12813 -1;12983 -1;1\
    3122 -1;13342 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01897 P002.0921;06059 P002.0951;12325 P002.0955;07271 P002.0942;12387 P002.0931;09555 P002.094\
    9;12562 P002.0932;09927 P002.0943;12692 P002.0933;09555 P002.0952;12562 P002.0934;09927 P002.0\
    944;12692 P002.0935;12813 P002.0950;12983 P002.0936;13122 P002.0945;13342 P002.0937"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (143303) 16777216, degreeTerms% "04509 1;0451\
    3 -1;16143 -1;16532 -1;16554 -2;17793 -2;17854 -1;21578 -1;21696 -2;22122 -2;22196 -4;2277\
    2 -4;22929 -2;23296 -2;23511 -1;23637 -1;23676 -2;23764 -2;23828 -1;23904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04513 P002.0922;16143 R000.0166;16532 R000.0167;16554 R000.0168;17793 R000.0169;16554 R000.017\
    0;17793 R000.0171;17854 R000.0172;21578 R000.0173;21696 R000.0174;22122 R000.0175;22196 R000.0\
    176;22772 R000.0177;22196 R000.0178;22772 R000.0179;22929 R000.0180;23296 R000.0181;21696 R000\
    .0182;22122 R000.0183;22196 R000.0184;22772 R000.0185;22196 R000.0186;22772 R000.0187;22929 R0\
    00.0188;23296 R000.0189;23511 R000.0190;23637 R000.0191;23676 R000.0192;23764 R000.0193;23676 \
    R000.0194;23764 R000.0195;23828 R000.0196;23904 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-146493) 33554432, degreeTerms% "04509 1;04512 -\
    1;16402 -1;16532 -1;17736 -2;17793 -2;21561 -1;21578 -1;22085 -2;22122 -2;22717 -4;22772 -4;23\
    248 -2;23296 -2;23616 -1;23637 -1;23716 -2;23764 -2;23862 -1;23904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04512 P002.0922;16402 R000.0198;16532 R000.0167;17736 R000.0199;17793 R000.0169;17736 R000.020\
    0;17793 R000.0171;21561 R000.0201;21578 R000.0173;22085 R000.0202;22122 R000.0175;22717 R000.0\
    203;22772 R000.0177;22717 R000.0204;22772 R000.0179;23248 R000.0205;23296 R000.0181;22085 R000\
    .0206;22122 R000.0183;22717 R000.0207;22772 R000.0185;22717 R000.0208;22772 R000.0187;23248 R0\
    00.0209;23296 R000.0189;23616 R000.0210;23637 R000.0191;23716 R000.0211;23764 R000.0193;23716 \
    R000.0212;23764 R000.0195;23862 R000.0213;23904 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 -\
    1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;22\
    717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;23794 \
    -1;23828 -1;23862 -1;23904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04511 R000.0214;16418 R000.0215;16554 R000.0168;17736 R000.0199;17793 R000.0169;17769 R000.021\
    6;17854 R000.0172;21561 R000.0201;21578 R000.0173;22151 R000.0217;22196 R000.0176;22717 R000.0\
    203;22772 R000.0177;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;22151 R000\
    .0219;22196 R000.0184;22717 R000.0207;22772 R000.0185;22890 R000.0220;22929 R000.0188;23248 R0\
    00.0209;23296 R000.0189;23653 R000.0221;23676 R000.0192;23716 R000.0211;23764 R000.0193;23794 \
    R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-486311) 67108864, degreeTerms% "04509 1;04511 \
    -1;16418 -1;16554 -1;17736 -1;17793 -1;17769 -1;17854 -1;21561 -1;21578 -1;22151 -2;22196 -2;2\
    2717 -2;22772 -2;22890 -2;22929 -2;23248 -2;23296 -2;23653 -1;23676 -1;23716 -1;23764 -1;2379\
    4 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04509 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 \
    -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;2\
    3248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;2379\
    4 -1;23828 -1;23862 -1;23904 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04510 R000.0223;21631 R000.0224;21696 R000.0174;22085 R000.0202;22122 R000.0175;22151 R000.021\
    7;22196 R000.0176;22717 R000.0203;22772 R000.0177;22151 R000.0225;22196 R000.0178;22717 R000.0\
    204;22772 R000.0179;22890 R000.0218;22929 R000.0180;23248 R000.0205;23296 R000.0181;23486 R000\
    .0226;23511 R000.0190;23616 R000.0210;23637 R000.0191;23653 R000.0221;23676 R000.0192;23716 R0\
    00.0211;23764 R000.0193;23653 R000.0227;23676 R000.0194;23716 R000.0212;23764 R000.0195;23794 \
    R000.0222;23828 R000.0196;23862 R000.0213;23904 R000.0197"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-452457) 33554432, degreeTerms% "04509 1;04510 \
    -1;21631 -1;21696 -1;22085 -1;22122 -1;22151 -2;22196 -2;22717 -2;22772 -2;22890 -1;22929 -1;2\
    3248 -1;23296 -1;23486 -1;23511 -1;23616 -1;23637 -1;23653 -2;23676 -2;23716 -2;23764 -2;2379\
    4 -1;23828 -1;23862 -1;23904 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1010831) 16777216, degreeTerms% "01912 1;0\
    1916 -1;04519 -1;06142 -1;06304 -2;08767 -2;09129 -1;12066 -1;12291 -1;12438 -1;12572 -2;1\
    2740 -2;12989 -1;13348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01916 P002.0921;04519 P002.0922;06142 P002.0923;06304 P002.0924;08767 P002.0925;06304 P002.092\
    6;08767 P002.0927;09129 P002.0928;12066 P002.0929;12291 P002.0930;12438 P002.0931;12572 P002.0\
    953;12740 P002.0957;12572 P002.0954;12740 P002.0958;12989 P002.0936;13348 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-271845) 33554432, degreeTerms% "01912 1;01915 \
    -1;04838 -1;06142 -1;07212 -2;08767 -2;11969 -1;12066 -1;07277 -1;12438 -1;10046 -2;12740 -2;1\
    3128 -1;13348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01915 P002.0921;04838 P002.0938;06142 P002.0923;07212 P002.0939;08767 P002.0925;07212 P002.094\
    0;08767 P002.0927;11969 P002.0941;12066 P002.0929;07277 P002.0942;12438 P002.0931;10046 P002.0\
    943;12740 P002.0957;10046 P002.0944;12740 P002.0958;13128 P002.0945;13348 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;01914 -\
    1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;12572 -1;10\
    046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.094\
    8;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0\
    943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows03360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03376


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-82853) 16777216, degreeTerms% "01912 1;0191\
    4 -1;05197 -1;06304 -1;07212 -1;08767 -1;08575 -1;09129 -1;11969 -1;12066 -1;09603 -1;1257\
    2 -1;10046 -1;12740 -1;12819 -1;12989 -1;13128 -1;13348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01914 P002.0946;05197 P002.0947;06304 P002.0924;07212 P002.0939;08767 P002.0925;08575 P002.094\
    8;09129 P002.0928;11969 P002.0941;12066 P002.0929;09603 P003.0960;12572 P002.0953;10046 P002.0\
    943;12740 P002.0957;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01912 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-554407) 8388608, degreeTerms% "01912 1;0191\
    3 -1;05970 -1;12291 -1;07277 -1;12438 -1;09603 -2;12572 -2;10046 -2;12740 -2;12819 -1;1298\
    9 -1;13128 -1;13348 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01913 P002.0921;05970 P002.0951;12291 P002.0930;07277 P002.0942;12438 P002.0931;09603 P003.096\
    0;12572 P002.0953;10046 P002.0943;12740 P002.0957;09603 P003.0962;12572 P002.0954;10046 P002.0\
    944;12740 P002.0958;12819 P002.0950;12989 P002.0936;13128 P002.0945;13348 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-393061) 33554432, degreeTerms% "04514 1;04519 -\
    1;16144 -1;16538 -1;16563 -2;17801 -2;17857 -1;21579 -1;21685 -1;22123 -1;22198 -2;22773 -2;22\
    931 -1;23297 -1;21697 -1;22129 -1;22205 -2;22781 -2;22937 -1;23304 -1;23512 -1;23638 -1;23678 \
    -2;23765 -2;23829 -1;23905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04519 P002.0922;16144 R000.0166;16538 R000.0167;16563 R000.0168;17801 R000.0169;16563 R000.017\
    0;17801 R000.0171;17857 R000.0172;21579 R000.0173;21685 R000.0174;22123 R000.0175;22198 R000.0\
    176;22773 R000.0177;22198 R000.0178;22773 R000.0179;22931 R000.0180;23297 R000.0181;21697 R000\
    .0182;22129 R000.0183;22205 R000.0184;22781 R000.0185;22205 R000.0186;22781 R000.0187;22937 R0\
    00.0188;23304 R000.0189;23512 R000.0190;23638 R000.0191;23678 R000.0192;23765 R000.0193;23678 \
    R000.0194;23765 R000.0195;23829 R000.0196;23905 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2282857) 33554432, degreeTerms% "04514 1;04518 \
    -1;16403 -1;16538 -1;17737 -2;17801 -2;21562 -1;21579 -1;22086 -1;22123 -1;22718 -2;22773 -2;2\
    3249 -1;23297 -1;22092 -1;22129 -1;22726 -2;22781 -2;23256 -1;23304 -1;23617 -1;23638 -1;2371\
    7 -2;23765 -2;23863 -1;23905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04518 P002.0922;16403 R000.0198;16538 R000.0167;17737 R000.0199;17801 R000.0169;17737 R000.020\
    0;17801 R000.0171;21562 R000.0201;21579 R000.0173;22086 R000.0202;22123 R000.0175;22718 R000.0\
    203;22773 R000.0177;22718 R000.0204;22773 R000.0179;23249 R000.0205;23297 R000.0181;22092 R000\
    .0206;22129 R000.0183;22726 R000.0207;22781 R000.0185;22726 R000.0208;22781 R000.0187;23256 R0\
    00.0209;23304 R000.0189;23617 R000.0210;23638 R000.0191;23717 R000.0211;23765 R000.0193;23717 \
    R000.0212;23765 R000.0195;23863 R000.0213;23905 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;0451\
    7 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;2219\
    8 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;2278\
    1 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;2382\
    9 -1;23863 -1;23905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04517 R000.0214;16421 R000.0215;16563 R000.0168;17737 R000.0199;17801 R000.0169;17772 R000.021\
    6;17857 R000.0172;21562 R000.0201;21579 R000.0173;22153 R000.0217;22198 R000.0176;22718 R000.0\
    203;22773 R000.0177;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;22160 R000\
    .0219;22205 R000.0184;22726 R000.0207;22781 R000.0185;22898 R000.0220;22937 R000.0188;23256 R0\
    00.0209;23304 R000.0189;23655 R000.0221;23678 R000.0192;23717 R000.0211;23765 R000.0193;23795 \
    R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (461087) 16777216, degreeTerms% "04514 1;0451\
    7 -1;16421 -1;16563 -1;17737 -1;17801 -1;17772 -1;17857 -1;21562 -1;21579 -1;22153 -1;2219\
    8 -1;22718 -1;22773 -1;22892 -1;22931 -1;23249 -1;23297 -1;22160 -1;22205 -1;22726 -1;2278\
    1 -1;22898 -1;22937 -1;23256 -1;23304 -1;23655 -1;23678 -1;23717 -1;23765 -1;23795 -1;2382\
    9 -1;23863 -1;23905 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-4648497) 67108864, degreeTerms% "04514 1;04516 \
    -1;21621 -1;21685 -1;22086 -1;22123 -1;22153 -2;22198 -2;22718 -2;22773 -2;22892 -1;22931 -1;2\
    3249 -1;23297 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;2379\
    5 -1;23829 -1;23863 -1;23905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04516 P002.0922;21621 R000.0224;21685 R000.0174;22086 R000.0202;22123 R000.0175;22153 R000.021\
    7;22198 R000.0176;22718 R000.0203;22773 R000.0177;22153 R000.0225;22198 R000.0178;22718 R000.0\
    204;22773 R000.0179;22892 R000.0218;22931 R000.0180;23249 R000.0205;23297 R000.0181;23487 R000\
    .0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R0\
    00.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 \
    R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04514 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-441065) 16777216, degreeTerms% "04514 1;04515 -\
    1;21632 -1;21697 -1;22092 -1;22129 -1;22160 -2;22205 -2;22726 -2;22781 -2;22898 -1;22937 -1;23\
    256 -1;23304 -1;23487 -1;23512 -1;23617 -1;23638 -1;23655 -2;23678 -2;23717 -2;23765 -2;23795 \
    -1;23829 -1;23863 -1;23905 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04515 P002.0922;21632 R000.0228;21697 R000.0182;22092 R000.0206;22129 R000.0183;22160 R000.021\
    9;22205 R000.0184;22726 R000.0207;22781 R000.0185;22160 R000.0229;22205 R000.0186;22726 R000.0\
    208;22781 R000.0187;22898 R000.0220;22937 R000.0188;23256 R000.0209;23304 R000.0189;23487 R000\
    .0226;23512 R000.0190;23617 R000.0210;23638 R000.0191;23655 R000.0221;23678 R000.0192;23717 R0\
    00.0211;23765 R000.0193;23655 R000.0227;23678 R000.0194;23717 R000.0212;23765 R000.0195;23795 \
    R000.0222;23829 R000.0196;23863 R000.0213;23905 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.DegreeTransfer.More.x4Mask633At5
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-3518695) 67108864, degreeTerms% "04520 1;04524 \
    -1;16145 -1;16539 -1;16564 -2;17802 -2;17858 -1;21580 -1;21688 -2;22124 -2;22199 -4;22774 -4;2\
    2932 -2;23298 -2;23513 -1;23639 -1;23679 -2;23766 -2;23830 -1;23906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04524 P002.0922;16145 R000.0166;16539 R000.0167;16564 R000.0168;17802 R000.0169;16564 R000.017\
    0;17802 R000.0171;17858 R000.0172;21580 R000.0173;21688 R000.0174;22124 R000.0175;22199 R000.0\
    176;22774 R000.0177;22199 R000.0178;22774 R000.0179;22932 R000.0180;23298 R000.0181;21688 R000\
    .0182;22124 R000.0183;22199 R000.0184;22774 R000.0185;22199 R000.0186;22774 R000.0187;22932 R0\
    00.0188;23298 R000.0189;23513 R000.0190;23639 R000.0191;23679 R000.0192;23766 R000.0193;23679 \
    R000.0194;23766 R000.0195;23830 R000.0196;23906 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (347325) 33554432, degreeTerms% "04520 1;0452\
    3 -1;16404 -1;16539 -1;17738 -2;17802 -2;21563 -1;21580 -1;22087 -2;22124 -2;22719 -4;2277\
    4 -4;23250 -2;23298 -2;23618 -1;23639 -1;23718 -2;23766 -2;23864 -1;23906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04523 P002.0922;16404 R000.0198;16539 R000.0167;17738 R000.0199;17802 R000.0169;17738 R000.020\
    0;17802 R000.0171;21563 R000.0201;21580 R000.0173;22087 R000.0202;22124 R000.0175;22719 R000.0\
    203;22774 R000.0177;22719 R000.0204;22774 R000.0179;23250 R000.0205;23298 R000.0181;22087 R000\
    .0206;22124 R000.0183;22719 R000.0207;22774 R000.0185;22719 R000.0208;22774 R000.0187;23250 R0\
    00.0209;23298 R000.0189;23618 R000.0210;23639 R000.0191;23718 R000.0211;23766 R000.0193;23718 \
    R000.0212;23766 R000.0195;23864 R000.0213;23906 R000.0197"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;0\
    4522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;2\
    2199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;2\
    3766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04522 R000.0214;16422 R000.0215;16564 R000.0168;17738 R000.0199;17802 R000.0169;17773 R000.021\
    6;17858 R000.0172;21563 R000.0201;21580 R000.0173;22154 R000.0217;22199 R000.0176;22719 R000.0\
    203;22774 R000.0177;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;22154 R000\
    .0219;22199 R000.0184;22719 R000.0207;22774 R000.0185;22893 R000.0220;22932 R000.0188;23250 R0\
    00.0209;23298 R000.0189;23656 R000.0221;23679 R000.0192;23718 R000.0211;23766 R000.0193;23796 \
    R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1269079) 67108864, degreeTerms% "04520 1;0\
    4522 -1;16422 -1;16564 -1;17738 -1;17802 -1;17773 -1;17858 -1;21563 -1;21580 -1;22154 -2;2\
    2199 -2;22719 -2;22774 -2;22893 -2;22932 -2;23250 -2;23298 -2;23656 -1;23679 -1;23718 -1;2\
    3766 -1;23796 -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04520 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -\
    1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23\
    250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 \
    -1;23830 -1;23864 -1;23906 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04521 R000.0223;21623 R000.0224;21688 R000.0174;22087 R000.0202;22124 R000.0175;22154 R000.021\
    7;22199 R000.0176;22719 R000.0203;22774 R000.0177;22154 R000.0225;22199 R000.0178;22719 R000.0\
    204;22774 R000.0179;22893 R000.0218;22932 R000.0180;23250 R000.0205;23298 R000.0181;23488 R000\
    .0226;23513 R000.0190;23618 R000.0210;23639 R000.0191;23656 R000.0221;23679 R000.0192;23718 R0\
    00.0211;23766 R000.0193;23656 R000.0227;23679 R000.0194;23718 R000.0212;23766 R000.0195;23796 \
    R000.0222;23830 R000.0196;23864 R000.0213;23906 R000.0197"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (932375) 67108864, degreeTerms% "04520 1;04521 -\
    1;21623 -1;21688 -1;22087 -1;22124 -1;22154 -2;22199 -2;22719 -2;22774 -2;22893 -1;22932 -1;23\
    250 -1;23298 -1;23488 -1;23513 -1;23618 -1;23639 -1;23656 -2;23679 -2;23718 -2;23766 -2;23796 \
    -1;23830 -1;23864 -1;23906 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-1325385) 16777216, degreeTerms% "01932 1;0\
    1937 -1;04531 -1;06149 -1;06311 -1;08774 -1;06332 -1;08788 -1;09141 -1;12078 -1;12312 -1;1\
    2369 -1;12542 -1;12642 -1;12584 -1;12731 -1;12996 -1;13355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01937 P002.0921;04531 P002.0922;06149 P002.0923;06311 P002.0924;08774 P002.0925;06332 P002.092\
    6;08788 P002.0927;09141 P002.0928;12078 P002.0929;12312 P002.0955;12369 P002.0931;12542 P003.0\
    963;12642 P002.0933;12584 P002.0934;12731 P002.0935;12996 P002.0936;13355 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2714211) 67108864, degreeTerms% "01932 1;0\
    1936 -1;04807 -1;06149 -1;07126 -1;08774 -1;07186 -1;08788 -1;11975 -1;12078 -1;07235 -1;1\
    2369 -1;09850 -1;12642 -1;09976 -1;12731 -1;13083 -1;13355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01936 P002.0921;04807 P002.0938;06149 P002.0923;07126 P002.0939;08774 P002.0925;07186 P002.094\
    0;08788 P002.0927;11975 P002.0941;12078 P002.0929;07235 P002.0942;12369 P002.0931;09850 P002.0\
    943;12642 P002.0933;09976 P002.0944;12731 P002.0935;13083 P002.0945;13355 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows03376
end
end

/- ENReplay.Batches.Degree.B0053 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows03392


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (501759) 16777216, degreeTerms% "01932 1;0193\
    5 -1;05099 -1;06311 -1;07126 -1;08774 -1;08588 -1;09141 -1;11975 -1;12078 -1;09530 -1;1254\
    2 -1;09850 -1;12642 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01935 P002.0921;05099 P002.0947;06311 P002.0924;07126 P002.0939;08774 P002.0925;08588 P002.094\
    8;09141 P002.0928;11975 P002.0941;12078 P002.0929;09530 P003.0960;12542 P003.0963;09850 P002.0\
    943;12642 P002.0933;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1771321) 67108864, degreeTerms% "01932 1;01934 \
    -1;05204 -1;06332 -1;07186 -1;08788 -1;08588 -1;09141 -1;11975 -1;12078 -1;09595 -1;12584 -1;0\
    9976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01934 P002.0921;05204 P002.0956;06332 P002.0926;07186 P002.0940;08788 P002.0927;08588 P002.094\
    8;09141 P002.0928;11975 P002.0941;12078 P002.0929;09595 P002.0952;12584 P002.0934;09976 P002.0\
    944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01932 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2346211) 16777216, degreeTerms% "01932 1;01933 \
    -1;05982 -1;12312 -1;07235 -1;12369 -1;09530 -1;12542 -1;09850 -1;12642 -1;09595 -1;12584 -1;0\
    9976 -1;12731 -1;12774 -1;12996 -1;13083 -1;13355 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01933 P002.0921;05982 P002.0951;12312 P002.0955;07235 P002.0942;12369 P002.0931;09530 P003.096\
    0;12542 P003.0963;09850 P002.0943;12642 P002.0933;09595 P002.0952;12584 P002.0934;09976 P002.0\
    944;12731 P002.0935;12774 P002.0950;12996 P002.0936;13083 P002.0945;13355 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-5575895) 67108864, degreeTerms% "04525 1;04\
    531 -1;16146 -1;16540 -1;16565 -1;17803 -1;16568 -1;17805 -1;17860 -1;21582 -1;21690 -1;22\
    127 -1;22202 -1;22778 -1;22204 -1;22779 -1;22936 -1;23302 -1;21699 -1;22132 -1;22208 -1;22\
    785 -1;22210 -1;22786 -1;22941 -1;23308 -1;23516 -1;23642 -1;23682 -1;23767 -1;23684 -1;23\
    768 -1;23831 -1;23907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04531 P002.0922;16146 R000.0166;16540 R000.0167;16565 R000.0168;17803 R000.0169;16568 R000.017\
    0;17805 R000.0171;17860 R000.0172;21582 R000.0173;21690 R000.0174;22127 R000.0175;22202 R000.0\
    176;22778 R000.0177;22204 R000.0178;22779 R000.0179;22936 R000.0180;23302 R000.0181;21699 R000\
    .0182;22132 R000.0183;22208 R000.0184;22785 R000.0185;22210 R000.0186;22786 R000.0187;22941 R0\
    00.0188;23308 R000.0189;23516 R000.0190;23642 R000.0191;23682 R000.0192;23767 R000.0193;23684 \
    R000.0194;23768 R000.0195;23831 R000.0196;23907 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
      witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-992893) 67108864, degreeTerms% "04525 1;04530 -\
    1;16405 -1;16540 -1;17739 -1;17803 -1;17740 -1;17805 -1;21564 -1;21582 -1;22090 -1;22127 -1;22\
    723 -1;22778 -1;22724 -1;22779 -1;23254 -1;23302 -1;22095 -1;22132 -1;22730 -1;22785 -1;22731 \
    -1;22786 -1;23260 -1;23308 -1;23621 -1;23642 -1;23719 -1;23767 -1;23720 -1;23768 -1;23865 -1;2\
    3907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04530 P002.0922;16405 R000.0198;16540 R000.0167;17739 R000.0199;17803 R000.0169;17740 R000.020\
    0;17805 R000.0171;21564 R000.0201;21582 R000.0173;22090 R000.0202;22127 R000.0175;22723 R000.0\
    203;22778 R000.0177;22724 R000.0204;22779 R000.0179;23254 R000.0205;23302 R000.0181;22095 R000\
    .0206;22132 R000.0183;22730 R000.0207;22785 R000.0185;22731 R000.0208;22786 R000.0187;23260 R0\
    00.0209;23308 R000.0189;23621 R000.0210;23642 R000.0191;23719 R000.0211;23767 R000.0193;23720 \
    R000.0212;23768 R000.0195;23865 R000.0213;23907 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-2844525) 67108864, degreeTerms% "04525 1;04\
    529 -1;16423 -1;16565 -1;17739 -1;17803 -1;17775 -1;17860 -1;21564 -1;21582 -1;22157 -1;22\
    202 -1;22723 -1;22778 -1;22897 -1;22936 -1;23254 -1;23302 -1;22163 -1;22208 -1;22730 -1;22\
    785 -1;22902 -1;22941 -1;23260 -1;23308 -1;23659 -1;23682 -1;23719 -1;23767 -1;23797 -1;23\
    831 -1;23865 -1;23907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04529 P002.0922;16423 R000.0215;16565 R000.0168;17739 R000.0199;17803 R000.0169;17775 R000.021\
    6;17860 R000.0172;21564 R000.0201;21582 R000.0173;22157 R000.0217;22202 R000.0176;22723 R000.0\
    203;22778 R000.0177;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22163 R000\
    .0219;22208 R000.0184;22730 R000.0207;22785 R000.0185;22902 R000.0220;22941 R000.0188;23260 R0\
    00.0209;23308 R000.0189;23659 R000.0221;23682 R000.0192;23719 R000.0211;23767 R000.0193;23797 \
    R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-739885) 67108864, degreeTerms% "04525 1;04528 -\
    1;16426 -1;16568 -1;17740 -1;17805 -1;17775 -1;17860 -1;21564 -1;21582 -1;22159 -1;22204 -1;22\
    724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;22165 -1;22210 -1;22731 -1;22786 -1;22902 \
    -1;22941 -1;23260 -1;23308 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;2\
    3907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04528 P002.0922;16426 R000.0230;16568 R000.0170;17740 R000.0200;17805 R000.0171;17775 R000.021\
    6;17860 R000.0172;21564 R000.0201;21582 R000.0173;22159 R000.0225;22204 R000.0178;22724 R000.0\
    204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;22165 R000\
    .0229;22210 R000.0186;22731 R000.0208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R0\
    00.0209;23308 R000.0189;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 \
    R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.More.x4Mask633At3
      witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1403005) 8388608, degreeTerms% "04525 1;04527 -\
    1;21625 -1;21690 -1;22090 -1;22127 -1;22157 -1;22202 -1;22723 -1;22778 -1;22159 -1;22204 -1;22\
    724 -1;22779 -1;22897 -1;22936 -1;23254 -1;23302 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 \
    -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;2\
    3907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04527 P002.0922;21625 R000.0224;21690 R000.0174;22090 R000.0202;22127 R000.0175;22157 R000.021\
    7;22202 R000.0176;22723 R000.0203;22778 R000.0177;22159 R000.0225;22204 R000.0178;22724 R000.0\
    204;22779 R000.0179;22897 R000.0218;22936 R000.0180;23254 R000.0205;23302 R000.0181;23491 R000\
    .0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R0\
    00.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 \
    R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04525 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1076141) 8388608, degreeTerms% "04525 1;04526 -\
    1;21634 -1;21699 -1;22095 -1;22132 -1;22163 -1;22208 -1;22730 -1;22785 -1;22165 -1;22210 -1;22\
    731 -1;22786 -1;22902 -1;22941 -1;23260 -1;23308 -1;23491 -1;23516 -1;23621 -1;23642 -1;23659 \
    -1;23682 -1;23719 -1;23767 -1;23661 -1;23684 -1;23720 -1;23768 -1;23797 -1;23831 -1;23865 -1;2\
    3907 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04526 P002.0922;21634 R000.0228;21699 R000.0182;22095 R000.0206;22132 R000.0183;22163 R000.021\
    9;22208 R000.0184;22730 R000.0207;22785 R000.0185;22165 R000.0229;22210 R000.0186;22731 R000.0\
    208;22786 R000.0187;22902 R000.0220;22941 R000.0188;23260 R000.0209;23308 R000.0189;23491 R000\
    .0226;23516 R000.0190;23621 R000.0210;23642 R000.0191;23659 R000.0221;23682 R000.0192;23719 R0\
    00.0211;23767 R000.0193;23661 R000.0227;23684 R000.0194;23720 R000.0212;23768 R000.0195;23797 \
    R000.0222;23831 R000.0196;23865 R000.0213;23907 R000.0197"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.More.x4Mask633At5
      witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4376103) 67108864, degreeTerms% "01949 1;01953 \
    -1;04537 -1;06161 -1;06318 -2;08802 -2;09134 -1;12083 -1;12318 -1;12421 -1;12581 -2;12744 -2;1\
    3002 -1;13361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01953 P002.0921;04537 P002.0922;06161 P002.0923;06318 P002.0924;08802 P002.0925;06318 P002.092\
    6;08802 P002.0927;09134 P002.0928;12083 P002.0929;12318 P002.0930;12421 P002.0931;12581 P003.0\
    963;12744 P002.0933;12581 P003.0964;12744 P002.0935;13002 P002.0936;13361 P002.0937"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-3642785) 67108864, degreeTerms% "01949 1;0\
    1952 -1;04844 -1;06161 -1;07206 -2;08802 -2;11981 -1;12083 -1;07288 -1;12421 -1;10025 -2;1\
    2744 -2;13132 -1;13361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01952 P002.0921;04844 P002.0938;06161 P002.0923;07206 P002.0939;08802 P002.0925;07206 P002.094\
    0;08802 P002.0927;11981 P002.0941;12083 P002.0929;07288 P002.0942;12421 P002.0931;10025 P002.0\
    943;12744 P002.0933;10025 P002.0944;12744 P002.0935;13132 P002.0945;13361 P002.0937"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;0\
    1951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;1\
    2581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01951 P002.0946;05134 P002.0947;06318 P002.0924;07206 P002.0939;08802 P002.0925;08581 P002.094\
    8;09134 P002.0928;11981 P002.0941;12083 P002.0929;09589 P003.0960;12581 P003.0963;10025 P002.0\
    943;12744 P002.0933;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1075651) 33554432, degreeTerms% "01949 1;0\
    1951 -1;05134 -1;06318 -1;07206 -1;08802 -1;08581 -1;09134 -1;11981 -1;12083 -1;09589 -1;1\
    2581 -1;10025 -1;12744 -1;12823 -1;13002 -1;13132 -1;13361 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01949 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-419947) 16777216, degreeTerms% "01949 1;01950 \
    -1;05995 -1;12318 -1;07288 -1;12421 -1;09589 -2;12581 -2;10025 -2;12744 -2;12823 -1;13002 -1;1\
    3132 -1;13361 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01950 P002.0921;05995 P002.0951;12318 P002.0930;07288 P002.0942;12421 P002.0931;09589 P003.096\
    0;12581 P003.0963;10025 P002.0943;12744 P002.0933;09589 P003.0962;12581 P003.0964;10025 P002.0\
    944;12744 P002.0935;12823 P002.0950;13002 P002.0936;13132 P002.0945;13361 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-700513) 67108864, degreeTerms% "04532 1;04537 \
    -1;16147 -1;16542 -1;16566 -2;17807 -2;17859 -1;21583 -1;21691 -1;22128 -1;22203 -2;22780 -2;2\
    2935 -1;23303 -1;21700 -1;22133 -1;22209 -2;22787 -2;22940 -1;23309 -1;23517 -1;23643 -1;2368\
    3 -2;23769 -2;23832 -1;23908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04537 P002.0922;16147 R000.0166;16542 R000.0167;16566 R000.0168;17807 R000.0169;16566 R000.017\
    0;17807 R000.0171;17859 R000.0172;21583 R000.0173;21691 R000.0174;22128 R000.0175;22203 R000.0\
    176;22780 R000.0177;22203 R000.0178;22780 R000.0179;22935 R000.0180;23303 R000.0181;21700 R000\
    .0182;22133 R000.0183;22209 R000.0184;22787 R000.0185;22209 R000.0186;22787 R000.0187;22940 R0\
    00.0188;23309 R000.0189;23517 R000.0190;23643 R000.0191;23683 R000.0192;23769 R000.0193;23683 \
    R000.0194;23769 R000.0195;23832 R000.0196;23908 R000.0197"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
      witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (719643) 33554432, degreeTerms% "04532 1;04536 -\
    1;16407 -1;16542 -1;17741 -2;17807 -2;21565 -1;21583 -1;22091 -1;22128 -1;22725 -2;22780 -2;23\
    255 -1;23303 -1;22096 -1;22133 -1;22732 -2;22787 -2;23261 -1;23309 -1;23622 -1;23643 -1;23721 \
    -2;23769 -2;23866 -1;23908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04536 P002.0922;16407 R000.0198;16542 R000.0167;17741 R000.0199;17807 R000.0169;17741 R000.020\
    0;17807 R000.0171;21565 R000.0201;21583 R000.0173;22091 R000.0202;22128 R000.0175;22725 R000.0\
    203;22780 R000.0177;22725 R000.0204;22780 R000.0179;23255 R000.0205;23303 R000.0181;22096 R000\
    .0206;22133 R000.0183;22732 R000.0207;22787 R000.0185;22732 R000.0208;22787 R000.0187;23261 R0\
    00.0209;23309 R000.0189;23622 R000.0210;23643 R000.0191;23721 R000.0211;23769 R000.0193;23721 \
    R000.0212;23769 R000.0195;23866 R000.0213;23908 R000.0197"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
      witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03408


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04\
    535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22\
    203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22\
    787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23\
    832 -1;23866 -1;23908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04535 R000.0214;16424 R000.0215;16566 R000.0168;17741 R000.0199;17807 R000.0169;17774 R000.021\
    6;17859 R000.0172;21565 R000.0201;21583 R000.0173;22158 R000.0217;22203 R000.0176;22725 R000.0\
    203;22780 R000.0177;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;22164 R000\
    .0219;22209 R000.0184;22732 R000.0207;22787 R000.0185;22901 R000.0220;22940 R000.0188;23261 R0\
    00.0209;23309 R000.0189;23660 R000.0221;23683 R000.0192;23721 R000.0211;23769 R000.0193;23798 \
    R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-1157089) 67108864, degreeTerms% "04532 1;04\
    535 -1;16424 -1;16566 -1;17741 -1;17807 -1;17774 -1;17859 -1;21565 -1;21583 -1;22158 -1;22\
    203 -1;22725 -1;22780 -1;22896 -1;22935 -1;23255 -1;23303 -1;22164 -1;22209 -1;22732 -1;22\
    787 -1;22901 -1;22940 -1;23261 -1;23309 -1;23660 -1;23683 -1;23721 -1;23769 -1;23798 -1;23\
    832 -1;23866 -1;23908 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-987991) 67108864, degreeTerms% "04532 1;04534 -\
    1;21626 -1;21691 -1;22091 -1;22128 -1;22158 -2;22203 -2;22725 -2;22780 -2;22896 -1;22935 -1;23\
    255 -1;23303 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;23769 -2;23798 \
    -1;23832 -1;23866 -1;23908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04534 P002.0922;21626 R000.0224;21691 R000.0174;22091 R000.0202;22128 R000.0175;22158 R000.021\
    7;22203 R000.0176;22725 R000.0203;22780 R000.0177;22158 R000.0225;22203 R000.0178;22725 R000.0\
    204;22780 R000.0179;22896 R000.0218;22935 R000.0180;23255 R000.0205;23303 R000.0181;23492 R000\
    .0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R0\
    00.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 \
    R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04532 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (299279) 33554432, degreeTerms% "04532 1;0453\
    3 -1;21635 -1;21700 -1;22096 -1;22133 -1;22164 -2;22209 -2;22732 -2;22787 -2;22901 -1;2294\
    0 -1;23261 -1;23309 -1;23492 -1;23517 -1;23622 -1;23643 -1;23660 -2;23683 -2;23721 -2;2376\
    9 -2;23798 -1;23832 -1;23866 -1;23908 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04533 P002.0922;21635 R000.0228;21700 R000.0182;22096 R000.0206;22133 R000.0183;22164 R000.021\
    9;22209 R000.0184;22732 R000.0207;22787 R000.0185;22164 R000.0229;22209 R000.0186;22732 R000.0\
    208;22787 R000.0187;22901 R000.0220;22940 R000.0188;23261 R000.0209;23309 R000.0189;23492 R000\
    .0226;23517 R000.0190;23622 R000.0210;23643 R000.0191;23660 R000.0221;23683 R000.0192;23721 R0\
    00.0211;23769 R000.0193;23660 R000.0227;23683 R000.0194;23721 R000.0212;23769 R000.0195;23798 \
    R000.0222;23832 R000.0196;23866 R000.0213;23908 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.More.x4Mask633At5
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
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-8362567) 67108864, degreeTerms% "00074 1;00078 \
    -1;00289 -1;00530 -1;00595 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00078 P001.0443;00289 P001.0477;00530 P001.0478;00595 P001.0479;00683 P001.0480"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-4861317) 67108864, degreeTerms% "00074 1;00084 \
    -1;00279 -1;00530 -1;00579 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00084 P001.0443;00279 P001.0481;00530 P001.0478;00579 P001.0482;00683 P001.0480"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00074 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-3084933) 67108864, degreeTerms% "00074 1;00075 \
    -1;00450 -1;00595 -1;00579 -1;00683 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00075 P001.0443;00450 P001.0483;00579 P001.0482;00595 P001.0479;00683 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-416809) 33554432, degreeTerms% "00271 1;00272 -\
    1;01974 -1;02425 -1;02557 -1;02790 -1;02722 -1;02926 -1;03091 -1;03337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00272 P001.0481;01974 P001.0537;02425 P003.0965;02557 P001.0573;02790 P001.0528;02722 P001.053\
    6;02926 P001.0529;03091 P001.0534;03337 P001.0530"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-91119) 8388608, degreeTerms% "00271 1;00291 -1;\
    00878 -1;02425 -1;01448 -1;02790 -1;01522 -1;02926 -1;02278 -1;03337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00291 P001.0481;00878 P001.0566;01448 P001.0524;01522 P001.0525;02278 P001.0526;02425 P003.096\
    5;02790 P001.0528;02926 P001.0529;03337 P001.0530"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-251037) 16777216, degreeTerms% "00271 1;00281 -\
    1;01109 -1;02557 -1;01448 -1;02790 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00281 P001.0481;01109 P001.0572;01448 P001.0524;02030 P001.0532;02278 P001.0526;02557 P001.057\
    3;02790 P001.0528;03091 P001.0534;03337 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00271 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-128291) 33554432, degreeTerms% "00271 1;00275 \
    -1;01164 -1;02722 -1;01522 -1;02926 -1;02030 -1;03091 -1;02278 -1;03337 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00275 P001.0481;01164 P001.0535;01522 P001.0525;02030 P001.0532;02278 P001.0526;02722 P001.053\
    6;02926 P001.0529;03091 P001.0534;03337 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-2682649) 67108864, degreeTerms% "01969 1;0\
    1974 -1;04543 -1;06168 -1;06339 -1;08809 -1;06402 -1;08872 -1;09160 -1;12107 -1;12289 -1;1\
    2338 -1;12519 -1;12589 -1;12569 -1;12713 -1;13009 -1;13368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01974 P002.0921;04543 P002.0922;06168 P002.0923;06339 P002.0924;08809 P002.0925;06402 P002.092\
    6;08872 P002.0927;09160 P002.0928;12107 P002.0929;12289 P002.0955;12338 R000.0231;12519 P002.0\
    932;12589 P002.0933;12569 P002.0934;12713 P002.0935;13009 P002.0936;13368 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (170357) 67108864, degreeTerms% "01969 1;01973 -\
    1;04787 -1;06168 -1;07100 -1;08809 -1;07159 -1;08872 -1;11987 -1;12107 -1;07216 -1;12338 -1;09\
    801 -1;12589 -1;09948 -1;12713 -1;13056 -1;13368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01973 P002.0921;04787 P002.0938;06168 P002.0923;07100 P002.0939;08809 P002.0925;07159 P002.094\
    0;08872 P002.0927;11987 P002.0941;12107 P002.0929;07216 R000.0232;12338 R000.0231;09801 P002.0\
    943;12589 P002.0933;09948 P002.0944;12713 P002.0935;13056 P002.0945;13368 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (1678899) 67108864, degreeTerms% "01969 1;01972 \
    -1;05071 -1;06339 -1;07100 -1;08809 -1;08622 -1;09160 -1;11987 -1;12107 -1;09510 -1;12519 -1;0\
    9801 -1;12589 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01972 P002.0921;05071 P002.0947;06339 P002.0924;07100 P002.0939;08809 P002.0925;08622 P002.094\
    8;09160 P002.0928;11987 P002.0941;12107 P002.0929;09510 P002.0949;12519 P002.0932;09801 P002.0\
    943;12589 P002.0933;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (40297) 33554432, degreeTerms% "01969 1;0197\
    1 -1;05211 -1;06402 -1;07159 -1;08872 -1;08622 -1;09160 -1;11987 -1;12107 -1;09576 -1;1256\
    9 -1;09948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01971 P002.0921;05211 P002.0956;06402 P002.0926;07159 P002.0940;08872 P002.0927;08622 P002.094\
    8;09160 P002.0928;11987 P002.0941;12107 P002.0929;09576 P002.0952;12569 P002.0934;09948 P002.0\
    944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01969 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-949903) 67108864, degreeTerms% "01969 1;01970 \
    -1;06026 -1;12289 -1;07216 -1;12338 -1;09510 -1;12519 -1;09801 -1;12589 -1;09576 -1;12569 -1;0\
    9948 -1;12713 -1;12747 -1;13009 -1;13056 -1;13368 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01970 P002.0921;06026 P002.0951;12289 P002.0955;07216 R000.0232;12338 R000.0231;09510 P002.094\
    9;12519 P002.0932;09801 P002.0943;12589 P002.0933;09576 P002.0952;12569 P002.0934;09948 P002.0\
    944;12713 P002.0935;12747 P002.0950;13009 P002.0936;13056 P002.0945;13368 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows03408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03424


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-2553349) 67108864, degreeTerms% "04538 1;04543 \
    -1;16148 -1;16543 -1;16569 -1;17808 -1;16578 -1;17817 -1;17863 -1;21587 -1;21704 -2;22141 -2;2\
    2220 -2;22803 -2;22225 -2;22806 -2;22953 -2;23324 -2;23522 -1;23644 -1;23685 -1;23770 -1;2368\
    7 -1;23773 -1;23833 -1;23909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04543 P002.0922;16148 R000.0166;16543 R000.0167;16569 R000.0168;17808 R000.0169;16578 R000.017\
    0;17817 R000.0171;17863 R000.0172;21587 R000.0173;21704 R000.0174;22141 R000.0175;22220 R000.0\
    176;22803 R000.0177;22225 R000.0178;22806 R000.0179;22953 R000.0180;23324 R000.0181;21704 R000\
    .0182;22141 R000.0183;22220 R000.0184;22803 R000.0185;22225 R000.0186;22806 R000.0187;22953 R0\
    00.0188;23324 R000.0189;23522 R000.0190;23644 R000.0191;23685 R000.0192;23770 R000.0193;23687 \
    R000.0233;23773 R000.0195;23833 R000.0196;23909 R000.0197"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (990217) 67108864, degreeTerms% "04538 1;0454\
    2 -1;16408 -1;16543 -1;17742 -1;17808 -1;17745 -1;17817 -1;21566 -1;21587 -1;22104 -2;2214\
    1 -2;22748 -2;22803 -2;22751 -2;22806 -2;23276 -2;23324 -2;23623 -1;23644 -1;23722 -1;2377\
    0 -1;23725 -1;23773 -1;23867 -1;23909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04542 P002.0922;16408 R000.0198;16543 R000.0167;17742 R000.0199;17808 R000.0169;17745 R000.020\
    0;17817 R000.0171;21566 R000.0201;21587 R000.0173;22104 R000.0202;22141 R000.0175;22748 R000.0\
    203;22803 R000.0177;22751 R000.0204;22806 R000.0179;23276 R000.0205;23324 R000.0181;22104 R000\
    .0206;22141 R000.0183;22748 R000.0207;22803 R000.0185;22751 R000.0208;22806 R000.0187;23276 R0\
    00.0209;23324 R000.0189;23623 R000.0210;23644 R000.0191;23722 R000.0211;23770 R000.0193;23725 \
    R000.0212;23773 R000.0195;23867 R000.0213;23909 R000.0197"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1674897) 33554432, degreeTerms% "04538 1;04541 \
    -1;16427 -1;16569 -1;17742 -1;17808 -1;17780 -1;17863 -1;21566 -1;21587 -1;22175 -2;22220 -2;2\
    2748 -2;22803 -2;22914 -2;22953 -2;23276 -2;23324 -2;23662 -1;23685 -1;23722 -1;23770 -1;2379\
    9 -1;23833 -1;23867 -1;23909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04541 P002.0922;16427 R000.0215;16569 R000.0168;17742 R000.0199;17808 R000.0169;17780 R000.021\
    6;17863 R000.0172;21566 R000.0201;21587 R000.0173;22175 R000.0217;22220 R000.0176;22748 R000.0\
    203;22803 R000.0177;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22175 R000\
    .0219;22220 R000.0184;22748 R000.0207;22803 R000.0185;22914 R000.0220;22953 R000.0188;23276 R0\
    00.0209;23324 R000.0189;23662 R000.0221;23685 R000.0192;23722 R000.0211;23770 R000.0193;23799 \
    R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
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
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (40721) 67108864, degreeTerms% "04538 1;0454\
    0 -1;16436 -1;16578 -1;17745 -1;17817 -1;17780 -1;17863 -1;21566 -1;21587 -1;22180 -2;2222\
    5 -2;22751 -2;22806 -2;22914 -2;22953 -2;23276 -2;23324 -2;23664 -1;23687 -1;23725 -1;2377\
    3 -1;23799 -1;23833 -1;23867 -1;23909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04540 P002.0922;16436 R000.0230;16578 R000.0170;17745 R000.0200;17817 R000.0171;17780 R000.021\
    6;17863 R000.0172;21566 R000.0201;21587 R000.0173;22180 R000.0225;22225 R000.0178;22751 R000.0\
    204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;22180 R000\
    .0229;22225 R000.0186;22751 R000.0208;22806 R000.0187;22914 R000.0220;22953 R000.0188;23276 R0\
    00.0209;23324 R000.0189;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 \
    R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.More.x4Mask633At3
      witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04538 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04\
    539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22\
    225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23\
    644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23\
    833 -1;23867 -1;23909 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04539 R000.0223;21639 R000.0224;21704 R000.0174;22104 R000.0202;22141 R000.0175;22175 R000.021\
    7;22220 R000.0176;22748 R000.0203;22803 R000.0177;22180 R000.0225;22225 R000.0178;22751 R000.0\
    204;22806 R000.0179;22914 R000.0218;22953 R000.0180;23276 R000.0205;23324 R000.0181;23497 R000\
    .0226;23522 R000.0190;23623 R000.0210;23644 R000.0191;23662 R000.0221;23685 R000.0192;23722 R0\
    00.0211;23770 R000.0193;23664 R000.0234;23687 R000.0233;23725 R000.0212;23773 R000.0195;23799 \
    R000.0222;23833 R000.0196;23867 R000.0213;23909 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-3836659) 67108864, degreeTerms% "04538 1;04\
    539 -1;21639 -1;21704 -1;22104 -1;22141 -1;22175 -1;22220 -1;22748 -1;22803 -1;22180 -1;22\
    225 -1;22751 -1;22806 -1;22914 -1;22953 -1;23276 -1;23324 -1;23497 -1;23522 -1;23623 -1;23\
    644 -1;23662 -1;23685 -1;23722 -1;23770 -1;23664 -1;23687 -1;23725 -1;23773 -1;23799 -1;23\
    833 -1;23867 -1;23909 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-11029667) 67108864, degreeTerms% "00100 1;0010\
    6 -1;00317 -1;00560 -2;00706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00106 P001.0443;00317 P001.0481;00560 P001.0478;00560 P001.0482;00706 P001.0480"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The checked pattern represented by entry 7 of the degree certificate. -/
noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00100 (by decide +kernel))

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 \
    -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

/-- The checked relabeling witnesses stored with local entry 7. -/
noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00101 P001.0569;00373 P001.0477;00560 P001.0478;00638 P001.0479;00706 P001.0480"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-5548107) 67108864, degreeTerms% "00100 1;00101 \
    -1;00373 -1;00560 -1;00638 -1;00706 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-4605677) 67108864, degreeTerms% "00306 1;00307 \
    -1;01990 -1;02454 -1;02591 -2;02845 -2;03112 -1;03358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00307 P001.0481;01990 P001.0537;02454 P003.0965;02591 P001.0573;02845 P001.0528;02591 P001.053\
    6;02845 P001.0570;03112 P001.0534;03358 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-497929) 16777216, degreeTerms% "00306 1;00319 \
    -1;00894 -1;02454 -1;01464 -2;02845 -2;02294 -1;03358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00319 P001.0481;00894 P001.0566;01464 P001.0524;01464 P001.0525;02294 P001.0526;02454 P003.096\
    5;02845 P001.0528;02845 P001.0570;03358 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00306 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -\
    1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00310 P001.0571;01122 P001.0572;01464 P001.0524;02051 P001.0532;02294 P001.0526;02591 P001.057\
    3;02845 P001.0528;03112 P001.0534;03358 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (202599) 33554432, degreeTerms% "00306 1;00310 -\
    1;01122 -1;02591 -1;01464 -1;02845 -1;02051 -1;03112 -1;02294 -1;03358 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1265845) 33554432, degreeTerms% "01986 1;0\
    1990 -1;04548 -1;06174 -1;06360 -2;08823 -2;09172 -1;12113 -1;12301 -1;12351 -1;12531 -2;1\
    2610 -2;13015 -1;13374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01990 P002.0921;04548 P002.0922;06174 P002.0923;06360 P002.0924;08823 P002.0925;06360 P002.092\
    6;08823 P002.0927;09172 P002.0928;12113 P002.0929;12301 P002.0955;12351 R000.0231;12531 P002.0\
    932;12610 P002.0933;12531 P002.0934;12610 P002.0935;13015 P002.0936;13374 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-154311) 67108864, degreeTerms% "01986 1;01989 \
    -1;04793 -1;06174 -1;07113 -2;08823 -2;11993 -1;12113 -1;07222 -1;12351 -1;09822 -2;12610 -2;1\
    3063 -1;13374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01989 P002.0921;04793 P002.0938;06174 P002.0923;07113 P002.0939;08823 P002.0925;07113 P002.094\
    0;08823 P002.0927;11993 P002.0941;12113 P002.0929;07222 R000.0232;12351 R000.0231;09822 P002.0\
    943;12610 P002.0933;09822 P002.0944;12610 P002.0935;13063 P002.0945;13374 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;01988 -\
    1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;12531 -1;09\
    822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.094\
    8;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0\
    943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows03424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03440


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (184759) 33554432, degreeTerms% "01986 1;0198\
    8 -1;05106 -1;06360 -1;07113 -1;08823 -1;08635 -1;09172 -1;11993 -1;12113 -1;09522 -1;1253\
    1 -1;09822 -1;12610 -1;12754 -1;13015 -1;13063 -1;13374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01988 P002.0946;05106 P002.0947;06360 P002.0924;07113 P002.0939;08823 P002.0925;08635 P002.094\
    8;09172 P002.0928;11993 P002.0941;12113 P002.0929;09522 P002.0949;12531 P002.0932;09822 P002.0\
    943;12610 P002.0933;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01986 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-176701) 4194304, degreeTerms% "01986 1;0198\
    7 -1;06033 -1;12301 -1;07222 -1;12351 -1;09522 -2;12531 -2;09822 -2;12610 -2;12754 -1;1301\
    5 -1;13063 -1;13374 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "01987 P002.0921;06033 P002.0951;12301 P002.0955;07222 R000.0232;12351 R000.0231;09522 P002.094\
    9;12531 P002.0932;09822 P002.0943;12610 P002.0933;09522 P002.0952;12531 P002.0934;09822 P002.0\
    944;12610 P002.0935;12754 P002.0950;13015 P002.0936;13063 P002.0945;13374 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2952921) 33554432, degreeTerms% "04544 1;04548 \
    -1;16149 -1;16544 -1;16572 -2;17810 -2;17865 -1;21588 -1;21705 -2;22142 -2;22222 -4;22804 -4;2\
    2954 -2;23325 -2;23523 -1;23645 -1;23686 -2;23771 -2;23834 -1;23910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04548 P002.0922;16149 R000.0166;16544 R000.0167;16572 R000.0168;17810 R000.0169;16572 R000.017\
    0;17810 R000.0171;17865 R000.0172;21588 R000.0173;21705 R000.0174;22142 R000.0175;22222 R000.0\
    176;22804 R000.0177;22222 R000.0178;22804 R000.0179;22954 R000.0180;23325 R000.0181;21705 R000\
    .0182;22142 R000.0183;22222 R000.0184;22804 R000.0185;22222 R000.0186;22804 R000.0187;22954 R0\
    00.0188;23325 R000.0189;23523 R000.0190;23645 R000.0191;23686 R000.0235;23771 R000.0193;23686 \
    R000.0233;23771 R000.0195;23834 R000.0196;23910 R000.0197"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.More.x4Mask633At0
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
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-963089) 67108864, degreeTerms% "04544 1;04547 -\
    1;16409 -1;16544 -1;17743 -2;17810 -2;21567 -1;21588 -1;22105 -2;22142 -2;22749 -4;22804 -4;23\
    277 -2;23325 -2;23624 -1;23645 -1;23723 -2;23771 -2;23868 -1;23910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04547 P002.0922;16409 R000.0198;16544 R000.0167;17743 R000.0199;17810 R000.0169;17743 R000.020\
    0;17810 R000.0171;21567 R000.0201;21588 R000.0173;22105 R000.0202;22142 R000.0175;22749 R000.0\
    203;22804 R000.0177;22749 R000.0204;22804 R000.0179;23277 R000.0205;23325 R000.0181;22105 R000\
    .0206;22142 R000.0183;22749 R000.0207;22804 R000.0185;22749 R000.0208;22804 R000.0187;23277 R0\
    00.0209;23325 R000.0189;23624 R000.0210;23645 R000.0191;23723 R000.0211;23771 R000.0193;23723 \
    R000.0212;23771 R000.0195;23868 R000.0213;23910 R000.0197"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.More.x4Mask633At1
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
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 \
    -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;2\
    2749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;2380\
    0 -1;23834 -1;23868 -1;23910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04546 R000.0214;16430 R000.0215;16572 R000.0168;17743 R000.0199;17810 R000.0169;17782 R000.021\
    6;17865 R000.0172;21567 R000.0201;21588 R000.0173;22177 R000.0217;22222 R000.0176;22749 R000.0\
    203;22804 R000.0177;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;22177 R000\
    .0219;22222 R000.0184;22749 R000.0207;22804 R000.0185;22915 R000.0220;22954 R000.0188;23277 R0\
    00.0209;23325 R000.0189;23663 R000.0236;23686 R000.0235;23723 R000.0211;23771 R000.0193;23800 \
    R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.More.x4Mask633At2
      witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1716147) 67108864, degreeTerms% "04544 1;04546 \
    -1;16430 -1;16572 -1;17743 -1;17810 -1;17782 -1;17865 -1;21567 -1;21588 -1;22177 -2;22222 -2;2\
    2749 -2;22804 -2;22915 -2;22954 -2;23277 -2;23325 -2;23663 -1;23686 -1;23723 -1;23771 -1;2380\
    0 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04544 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 \
    -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;2\
    3277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;2380\
    0 -1;23834 -1;23868 -1;23910 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "04545 R000.0223;21640 R000.0224;21705 R000.0174;22105 R000.0202;22142 R000.0175;22177 R000.021\
    7;22222 R000.0176;22749 R000.0203;22804 R000.0177;22177 R000.0225;22222 R000.0178;22749 R000.0\
    204;22804 R000.0179;22915 R000.0218;22954 R000.0180;23277 R000.0205;23325 R000.0181;23498 R000\
    .0226;23523 R000.0190;23624 R000.0210;23645 R000.0191;23663 R000.0236;23686 R000.0235;23723 R0\
    00.0211;23771 R000.0193;23663 R000.0234;23686 R000.0233;23723 R000.0212;23771 R000.0195;23800 \
    R000.0222;23834 R000.0196;23868 R000.0213;23910 R000.0197"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.More.x4Mask633At4
      witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-7142747) 67108864, degreeTerms% "04544 1;04545 \
    -1;21640 -1;21705 -1;22105 -1;22142 -1;22177 -2;22222 -2;22749 -2;22804 -2;22915 -1;22954 -1;2\
    3277 -1;23325 -1;23498 -1;23523 -1;23624 -1;23645 -1;23663 -2;23686 -2;23723 -2;23771 -2;2380\
    0 -1;23834 -1;23868 -1;23910 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-2726735) 33554432, degreeTerms% "00092 1;00093 \
    -1;00383 -1;00550 -1;00644 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00093 P001.0443;00383 P001.0483;00550 P001.0482;00644 P001.0479;00697 P001.0480"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The checked pattern represented by entry 9 of the degree certificate. -/
noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-11259031) 67108864, degreeTerms% "00092 1;0010\
    1 -1;00308 -1;00550 -1;00544 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 9. -/
noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00101 P001.0443;00308 P001.0481;00544 P001.0478;00550 P001.0482;00697 P001.0480"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00092 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-4269325) 67108864, degreeTerms% "00092 1;0009\
    6 -1;00367 -1;00644 -1;00544 -1;00697 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00096 P001.0443;00367 P001.0477;00544 P001.0478;00644 P001.0479;00697 P001.0480"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1
      EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-629851) 33554432, degreeTerms% "00365 1;00366 \
    -1;02011 -1;02466 -1;02595 -1;02887 -1;02743 -1;03002 -1;03199 -1;03445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00366 P001.0481;02011 P001.0537;02466 P003.0965;02595 P001.0533;02887 P001.0528;02743 P001.053\
    6;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1848869) 67108864, degreeTerms% "00365 1;0038\
    5 -1;00927 -1;02466 -1;01501 -1;02887 -1;01580 -1;03002 -1;02326 -1;03445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00385 P001.0481;00927 P001.0566;01501 P001.0524;01580 P001.0525;02326 P001.0526;02466 P003.096\
    5;02887 P001.0528;03002 P001.0529;03445 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (277245) 33554432, degreeTerms% "00365 1;00375 -\
    1;01125 -1;02595 -1;01501 -1;02887 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00375 P001.0481;01125 P001.0531;01501 P001.0524;02088 P001.0532;02326 P001.0526;02595 P001.053\
    3;02887 P001.0528;03199 P001.0534;03445 P001.0530"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00365 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (627785) 67108864, degreeTerms% "00365 1;00369 -\
    1;01206 -1;02743 -1;01580 -1;03002 -1;02088 -1;03199 -1;02326 -1;03445 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "00369 P001.0481;01206 P001.0535;01580 P001.0525;02088 P001.0532;02326 P001.0526;02743 P001.053\
    6;03002 P001.0529;03199 P001.0534;03445 P001.0530"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2
      EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02006 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-2728937) 67108864, degreeTerms% "02006 1;0\
    2011 -1;04554 -1;06188 -1;06346 -1;08837 -1;06381 -1;08886 -1;09153 -1;12131 -1;12306 -1;1\
    2356 -1;12532 -1;12624 -1;12576 -1;12720 -1;13022 -1;13381 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "02011 P002.0921;04554 P002.0922;06188 P002.0923;06346 P002.0924;08837 P002.0925;06381 P002.092\
    6;08886 P002.0927;09153 P002.0928;12131 P002.0929;12306 P002.0955;12356 R000.0231;12532 P003.0\
    963;12624 P002.0933;12576 P002.0934;12720 P002.0935;13022 P002.0936;13381 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0
      EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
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

end EN.Certificate.ReplayDegreeRows.Rows03440
end
end
end
