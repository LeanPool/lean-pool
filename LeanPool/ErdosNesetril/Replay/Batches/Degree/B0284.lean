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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part130
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskMoves.Rows18048
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Replay.Keys.P076
public import LeanPool.ErdosNesetril.Replay.Keys.P077

/-! Check a batch of weight rows from the degree contribution to the flag certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows18176


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-1349337) 33554432, degreeTerms% "15896 1;15898 \
    -1;43706 -1;44718 -1;44729 -1;47102 -1;44750 -2;47111 -2;47130 -2;47710 -2;47153 -1;47717 -1;4\
    7724 -1;47847 -1;44769 -1;47196 -1;47206 -1;47800 -1;47221 -2;47808 -2;47825 -2;47877 -2;4784\
    0 -1;47882 -1;47886 -1;47893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15898 B18048.289;43706 B18048.281;44718 B18048.239;44729 B18048.282;47102 B18048.240;44750 B18\
    048.268;47111 B18048.241;47130 B18048.269;47710 B18048.298;44750 B18048.283;47111 B18048.243;4\
    7130 B18048.284;47710 B18048.299;47153 B18048.270;47717 B18048.245;47724 B18048.271;47847 B180\
    48.246;44769 B18048.285;47196 B18048.255;47206 B18048.286;47800 B18048.256;47221 B18048.276;47\
    808 B18048.257;47825 B18048.277;47877 B18048.258;47221 B18048.287;47808 B18048.259;47825 B1804\
    8.288;47877 B18048.260;47840 B18048.278;47882 B18048.302;47886 B18048.279;47893 B18048.262"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15896 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-546785) 16777216, degreeTerms% "15896 1;15897 -\
    1;43715 -1;44727 -1;44733 -1;47104 -1;44759 -2;47124 -2;47134 -2;47711 -2;47160 -1;47719 -1;47\
    725 -1;47848 -1;44769 -1;47196 -1;47206 -1;47800 -1;47221 -2;47808 -2;47825 -2;47877 -2;47840 \
    -1;47882 -1;47886 -1;47893 -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15897 B18048.289;43715 B18048.303;44727 B18048.247;44733 B18048.294;47104 B18048.248;44759 B18\
    048.272;47124 B18048.249;47134 B18048.273;47711 B18048.300;44759 B18048.297;47124 B18048.251;4\
    7134 B18048.295;47711 B18048.301;47160 B18048.274;47719 B18048.253;47725 B18048.275;47848 B180\
    48.254;44769 B18048.285;47196 B18048.255;47206 B18048.286;47800 B18048.256;47221 B18048.276;47\
    808 B18048.257;47825 B18048.277;47877 B18048.258;47221 B18048.287;47808 B18048.259;47825 B1804\
    8.288;47877 B18048.260;47840 B18048.278;47882 B18048.302;47886 B18048.279;47893 B18048.262"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15902 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-626125) 67108864, degreeTerms% "15902 1;15904 -\
    1;38112 -1;40868 -1;40875 -2;43494 -3;43638 -1;44734 -2;47108 -2;47127 -4;47712 -6;47849 -2;47\
    210 -1;47805 -1;47823 -2;47878 -3;47894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15904 B18048.304;38112 B18048.231;40868 B18048.232;40875 B18048.233;43494 B18048.234;40875 B18\
    048.235;43494 B18048.236;43494 B18048.305;43638 B18048.238;44734 B18048.239;47108 B18048.240;4\
    7127 B18048.241;47712 B18048.242;47127 B18048.243;47712 B18048.244;47712 B18048.306;47849 B180\
    48.246;44734 B18048.247;47108 B18048.248;47127 B18048.249;47712 B18048.250;47127 B18048.251;47\
    712 B18048.252;47712 B18048.307;47849 B18048.254;47210 B18048.255;47805 B18048.256;47823 B1804\
    8.257;47878 B18048.308;47823 B18048.259;47878 B18048.290;47878 B18048.309;47894 B18048.262"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-626125) 67108864, degreeTerms% "15902 1;15904 -\
    1;38112 -1;40868 -1;40875 -2;43494 -3;43638 -1;44734 -2;47108 -2;47127 -4;47712 -6;47849 -2;47\
    210 -1;47805 -1;47823 -2;47878 -3;47894 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15902 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-626125) 67108864, degreeTerms% "15902 1;15904 -\
    1;38112 -1;40875 -2;43494 -3;40868 -1;43638 -1;44734 -2;47127 -4;47712 -6;47108 -2;47849 -2;47\
    210 -1;47823 -2;47878 -3;47805 -1;47894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15904 B18048.304;38112 B18048.231;40868 B18048.232;40875 B18048.233;43494 B18048.234;40875 B18\
    048.235;43494 B18048.236;43494 B18048.305;43638 B18048.238;44734 B18048.239;47108 B18048.240;4\
    7127 B18048.241;47712 B18048.242;47127 B18048.243;47712 B18048.244;47712 B18048.306;47849 B180\
    48.246;44734 B18048.247;47108 B18048.248;47127 B18048.249;47712 B18048.250;47127 B18048.251;47\
    712 B18048.252;47712 B18048.307;47849 B18048.254;47210 B18048.255;47805 B18048.256;47823 B1804\
    8.257;47878 B18048.308;47823 B18048.259;47878 B18048.290;47878 B18048.309;47894 B18048.262"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-626125) 67108864, degreeTerms% "15902 1;15904 -\
    1;38112 -1;40875 -2;43494 -3;40868 -1;43638 -1;44734 -2;47127 -4;47712 -6;47108 -2;47849 -2;47\
    210 -1;47823 -2;47878 -3;47805 -1;47894 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15902 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-407767) 67108864, degreeTerms% "15902 1;15903 -\
    1;43716 -1;44734 -4;47108 -2;47127 -4;47712 -4;47849 -1;44776 -1;47210 -4;47805 -2;47823 -4;47\
    878 -4;47894 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15903 B18048.280;43716 B18048.281;44734 B18048.239;44734 B18048.282;47108 B18048.240;44734 B18\
    048.310;47127 B18048.241;47127 B18048.269;47712 B18048.242;44734 B18048.311;47127 B18048.243;4\
    7127 B18048.284;47712 B18048.244;47108 B18048.270;47712 B18048.306;47712 B18048.312;47849 B180\
    48.246;44776 B18048.285;47210 B18048.255;47210 B18048.286;47805 B18048.256;47210 B18048.313;47\
    823 B18048.257;47823 B18048.277;47878 B18048.308;47210 B18048.314;47823 B18048.259;47823 B1804\
    8.288;47878 B18048.290;47805 B18048.278;47878 B18048.309;47878 B18048.315;47894 B18048.262"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-407767) 67108864, degreeTerms% "15902 1;15903 -\
    1;43716 -1;44734 -4;47108 -2;47127 -4;47712 -4;47849 -1;44776 -1;47210 -4;47805 -2;47823 -4;47\
    878 -4;47894 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15905 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-1102429) 33554432, degreeTerms% "15905 1;15\
    910 -1;38113 -1;40869 -1;40876 -1;43495 -1;40880 -1;43497 -1;43502 -1;43639 -1;44730 -1;47\
    106 -1;47115 -1;47712 -1;47131 -1;47714 -1;47721 -1;47850 -1;44735 -1;47109 -1;47128 -1;47\
    713 -1;47135 -1;47715 -1;47723 -1;47851 -1;47207 -1;47803 -1;47812 -1;47878 -1;47826 -1;47\
    879 -1;47885 -1;47895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15910 B18048.230;38113 B18048.231;40869 B18048.232;40876 B18048.233;43495 B18048.234;40880 B18\
    048.235;43497 B18048.236;43502 B18048.237;43639 B18048.238;44730 B18048.239;47106 B18048.240;4\
    7115 B18048.316;47712 B18048.298;47131 B18048.243;47714 B18048.244;47721 B18048.245;47850 B180\
    48.246;44735 B18048.247;47109 B18048.248;47128 B18048.249;47713 B18048.300;47135 B18048.251;47\
    715 B18048.252;47723 B18048.253;47851 B18048.254;47207 B18048.255;47803 B18048.256;47812 B1804\
    8.317;47878 B18048.258;47826 B18048.259;47879 B18048.260;47885 B18048.261;47895 B18048.262"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-1102429) 33554432, degreeTerms% "15905 1;15\
    910 -1;38113 -1;40869 -1;40876 -1;43495 -1;40880 -1;43497 -1;43502 -1;43639 -1;44730 -1;47\
    106 -1;47115 -1;47712 -1;47131 -1;47714 -1;47721 -1;47850 -1;44735 -1;47109 -1;47128 -1;47\
    713 -1;47135 -1;47715 -1;47723 -1;47851 -1;47207 -1;47803 -1;47812 -1;47878 -1;47826 -1;47\
    879 -1;47885 -1;47895 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15905 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-677179) 33554432, degreeTerms% "15905 1;15909 \
    -1;38117 -1;40876 -2;43495 -1;40887 -1;43502 -2;43639 -1;44723 -1;47115 -2;47712 -1;47120 -1;4\
    7721 -2;47850 -1;44740 -1;47128 -2;47713 -1;47142 -1;47723 -2;47851 -1;47202 -1;47812 -2;4787\
    8 -1;47818 -1;47885 -2;47895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15909 B18048.289;38117 B18048.264;40876 B18048.233;40876 B18048.265;43495 B18048.234;40887 B18\
    048.266;43502 B18048.237;43502 B18048.267;43639 B18048.238;44723 B18048.268;47115 B18048.316;4\
    7115 B18048.318;47712 B18048.298;47120 B18048.270;47721 B18048.245;47721 B18048.271;47850 B180\
    48.246;44740 B18048.272;47128 B18048.249;47128 B18048.273;47713 B18048.300;47142 B18048.274;47\
    723 B18048.253;47723 B18048.275;47851 B18048.254;47202 B18048.276;47812 B18048.317;47812 B1804\
    8.319;47878 B18048.258;47818 B18048.278;47885 B18048.261;47885 B18048.279;47895 B18048.262"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The checked pattern represented by entry 11 of the degree certificate. -/
noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15905 (by decide +kernel))

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1107757) 67108864, degreeTerms% "15905 1;1\
    5908 -1;38126 -1;40880 -2;43497 -1;40887 -1;43502 -2;43639 -1;44752 -1;47131 -2;47714 -1;4\
    7120 -1;47721 -2;47850 -1;44760 -1;47135 -2;47715 -1;47142 -1;47723 -2;47851 -1;47222 -1;4\
    7826 -2;47879 -1;47818 -1;47885 -2;47895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 11. -/
noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15908 B18048.289;38126 B18048.296;40880 B18048.235;40880 B18048.293;43497 B18048.236;40887 B18\
    048.266;43502 B18048.237;43502 B18048.267;43639 B18048.238;44752 B18048.311;47131 B18048.243;4\
    7131 B18048.284;47714 B18048.244;47120 B18048.270;47721 B18048.245;47721 B18048.271;47850 B180\
    48.246;44760 B18048.297;47135 B18048.251;47135 B18048.295;47715 B18048.252;47142 B18048.274;47\
    723 B18048.253;47723 B18048.275;47851 B18048.254;47222 B18048.314;47826 B18048.259;47826 B1804\
    8.288;47879 B18048.260;47818 B18048.278;47885 B18048.261;47885 B18048.279;47895 B18048.262"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15905 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-673341) 33554432, degreeTerms% "15905 1;15907 \
    -1;43708 -1;44730 -2;47106 -1;44723 -1;47115 -2;47712 -1;44752 -1;47131 -2;47714 -1;47120 -1;4\
    7721 -2;47850 -1;44770 -1;47207 -2;47803 -1;47202 -1;47812 -2;47878 -1;47222 -1;47826 -2;4787\
    9 -1;47818 -1;47885 -2;47895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15907 B18048.289;43708 B18048.320;44730 B18048.239;44730 B18048.282;47106 B18048.240;44723 B18\
    048.268;47115 B18048.316;47115 B18048.318;47712 B18048.298;44752 B18048.311;47131 B18048.243;4\
    7131 B18048.284;47714 B18048.244;47120 B18048.270;47721 B18048.245;47721 B18048.271;47850 B180\
    48.246;44770 B18048.321;47207 B18048.255;47207 B18048.286;47803 B18048.256;47202 B18048.276;47\
    812 B18048.317;47812 B18048.319;47878 B18048.258;47222 B18048.314;47826 B18048.259;47826 B1804\
    8.288;47879 B18048.260;47818 B18048.278;47885 B18048.261;47885 B18048.279;47895 B18048.262"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15905 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-713115) 16777216, degreeTerms% "15905 1;15906 \
    -1;43717 -1;44735 -2;47109 -1;44740 -1;47128 -2;47713 -1;44760 -1;47135 -2;47715 -1;47142 -1;4\
    7723 -2;47851 -1;44770 -1;47207 -2;47803 -1;47202 -1;47812 -2;47878 -1;47222 -1;47826 -2;4787\
    9 -1;47818 -1;47885 -2;47895 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15906 B18048.289;43717 B18048.303;44735 B18048.247;44735 B18048.294;47109 B18048.248;44740 B18\
    048.272;47128 B18048.249;47128 B18048.273;47713 B18048.300;44760 B18048.297;47135 B18048.251;4\
    7135 B18048.295;47715 B18048.252;47142 B18048.274;47723 B18048.253;47723 B18048.275;47851 B180\
    48.254;44770 B18048.321;47207 B18048.255;47207 B18048.286;47803 B18048.256;47202 B18048.276;47\
    812 B18048.317;47812 B18048.319;47878 B18048.258;47222 B18048.314;47826 B18048.259;47826 B1804\
    8.288;47879 B18048.260;47818 B18048.278;47885 B18048.261;47885 B18048.279;47895 B18048.262"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15911 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3333139) 67108864, degreeTerms% "15911 1;1\
    5915 -1;38114 -1;40881 -3;43505 -3;43640 -1;44717 -1;47110 -3;47716 -3;47853 -1;44736 -1;4\
    7136 -3;47727 -3;47860 -1;47194 -1;47806 -3;47880 -3;47896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15915 B18048.289;38114 B18048.231;40881 B18048.232;40881 B18048.233;43505 B18048.234;40881 B18\
    048.235;43505 B18048.236;43505 B18048.237;43640 B18048.238;44717 B18048.239;47110 B18048.240;4\
    7110 B18048.241;47716 B18048.298;47110 B18048.243;47716 B18048.299;47716 B18048.322;47853 B180\
    48.246;44736 B18048.247;47136 B18048.248;47136 B18048.249;47727 B18048.300;47136 B18048.251;47\
    727 B18048.301;47727 B18048.323;47860 B18048.254;47194 B18048.255;47806 B18048.256;47806 B1804\
    8.257;47880 B18048.258;47806 B18048.259;47880 B18048.260;47880 B18048.302;47896 B18048.262"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15911 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-547185) 16777216, degreeTerms% "15911 1;15914 \
    -1;38127 -1;40881 -1;40896 -2;43505 -2;43516 -1;43640 -1;44747 -1;47110 -1;47150 -2;47716 -2;4\
    7734 -1;47853 -1;44761 -1;47136 -1;47161 -2;47727 -2;47736 -1;47860 -1;47215 -1;47806 -1;4783\
    4 -2;47880 -2;47888 -1;47896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15914 B18048.324;38127 B18048.292;40881 B18048.232;40896 B18048.265;43505 B18048.234;40896 B18\
    048.293;43505 B18048.236;43516 B18048.267;43640 B18048.238;44747 B18048.282;47110 B18048.240;4\
    7150 B18048.269;47716 B18048.298;47150 B18048.284;47716 B18048.299;47734 B18048.271;47853 B180\
    48.246;44761 B18048.294;47136 B18048.248;47161 B18048.273;47727 B18048.300;47161 B18048.295;47\
    727 B18048.301;47736 B18048.275;47860 B18048.254;47215 B18048.286;47806 B18048.256;47834 B1804\
    8.277;47880 B18048.258;47834 B18048.288;47880 B18048.260;47888 B18048.325;47896 B18048.262"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18192


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15911 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-547185) 16777216, degreeTerms% "15911 1;15914 -\
    1;38127 -1;40881 -1;40896 -2;43505 -2;43516 -1;43640 -1;44747 -1;47110 -1;47150 -2;47716 -2;47\
    734 -1;47853 -1;44761 -1;47136 -1;47161 -2;47727 -2;47736 -1;47860 -1;47215 -1;47806 -1;47834 \
    -2;47880 -2;47888 -1;47896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15914 B18048.324;38127 B18048.292;40881 B18048.232;40896 B18048.265;43505 B18048.234;40896 B18\
    048.293;43505 B18048.236;43516 B18048.267;43640 B18048.238;44747 B18048.282;47110 B18048.240;4\
    7150 B18048.269;47716 B18048.298;47150 B18048.284;47716 B18048.299;47734 B18048.271;47853 B180\
    48.246;44761 B18048.294;47136 B18048.248;47161 B18048.273;47727 B18048.300;47161 B18048.295;47\
    727 B18048.301;47736 B18048.275;47860 B18048.254;47215 B18048.286;47806 B18048.256;47834 B1804\
    8.277;47880 B18048.258;47834 B18048.288;47880 B18048.260;47888 B18048.325;47896 B18048.262"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-547185) 16777216, degreeTerms% "15911 1;15914 -\
    1;38127 -1;40881 -1;40896 -2;43505 -2;43516 -1;43640 -1;44747 -1;47110 -1;47150 -2;47716 -2;47\
    734 -1;47853 -1;44761 -1;47136 -1;47161 -2;47727 -2;47736 -1;47860 -1;47215 -1;47806 -1;47834 \
    -2;47880 -2;47888 -1;47896 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15911 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-2422155) 67108864, degreeTerms% "15911 1;15913 \
    -1;43703 -1;44717 -1;44747 -3;47110 -3;47150 -3;47716 -3;47734 -1;47853 -1;44763 -1;47194 -1;4\
    7215 -3;47806 -3;47834 -3;47880 -3;47888 -1;47896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15913 B18048.289;43703 B18048.281;44717 B18048.239;44747 B18048.282;47110 B18048.240;44747 B18\
    048.268;47110 B18048.241;47150 B18048.269;47716 B18048.298;44747 B18048.283;47110 B18048.243;4\
    7150 B18048.284;47716 B18048.299;47150 B18048.270;47716 B18048.322;47734 B18048.271;47853 B180\
    48.246;44763 B18048.285;47194 B18048.255;47215 B18048.286;47806 B18048.256;47215 B18048.276;47\
    806 B18048.257;47834 B18048.277;47880 B18048.258;47215 B18048.287;47806 B18048.259;47834 B1804\
    8.288;47880 B18048.260;47834 B18048.278;47880 B18048.302;47888 B18048.325;47896 B18048.262"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The checked pattern represented by entry 3 of the degree certificate. -/
noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15911 (by decide +kernel))

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-2585817) 67108864, degreeTerms% "15911 1;15912 \
    -1;43718 -1;44736 -1;44761 -3;47136 -3;47161 -3;47727 -3;47736 -1;47860 -1;44763 -1;47194 -1;4\
    7215 -3;47806 -3;47834 -3;47880 -3;47888 -1;47896 -1"⟩

/-- The checked relabeling witnesses stored with local entry 3. -/
noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15912 B18048.289;43718 B18048.303;44736 B18048.247;44761 B18048.294;47136 B18048.248;44761 B18\
    048.272;47136 B18048.249;47161 B18048.273;47727 B18048.300;44761 B18048.297;47136 B18048.251;4\
    7161 B18048.295;47727 B18048.301;47161 B18048.274;47727 B18048.323;47736 B18048.275;47860 B180\
    48.254;44763 B18048.285;47194 B18048.255;47215 B18048.286;47806 B18048.256;47215 B18048.276;47\
    806 B18048.257;47834 B18048.277;47880 B18048.258;47215 B18048.287;47806 B18048.259;47834 B1804\
    8.288;47880 B18048.260;47834 B18048.278;47880 B18048.302;47888 B18048.325;47896 B18048.262"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15916 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-2385709) 67108864, degreeTerms% "15916 1;15919 \
    -1;38115 -1;40882 -3;43506 -3;43641 -1;44719 -2;47112 -6;47718 -6;47855 -2;47195 -1;47807 -3;4\
    7881 -3;47897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15919 B18048.289;38115 B18048.231;40882 B18048.232;40882 B18048.233;43506 B18048.234;40882 B18\
    048.235;43506 B18048.236;43506 B18048.237;43641 B18048.238;44719 B18048.239;47112 B18048.240;4\
    7112 B18048.241;47718 B18048.298;47112 B18048.243;47718 B18048.299;47718 B18048.322;47855 B180\
    48.246;44719 B18048.247;47112 B18048.248;47112 B18048.249;47718 B18048.300;47112 B18048.251;47\
    718 B18048.301;47718 B18048.323;47855 B18048.254;47195 B18048.255;47807 B18048.256;47807 B1804\
    8.257;47881 B18048.258;47807 B18048.259;47881 B18048.260;47881 B18048.302;47897 B18048.262"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15916 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-1325617) 67108864, degreeTerms% "15916 1;15918 \
    -1;38128 -1;40882 -1;40897 -2;43506 -2;43517 -1;43641 -1;44751 -2;47112 -2;47154 -4;47718 -4;4\
    7735 -2;47855 -2;47218 -1;47807 -1;47837 -2;47881 -2;47889 -1;47897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15918 B18048.324;38128 B18048.292;40882 B18048.232;40897 B18048.265;43506 B18048.234;40897 B18\
    048.293;43506 B18048.236;43517 B18048.267;43641 B18048.238;44751 B18048.282;47112 B18048.240;4\
    7154 B18048.269;47718 B18048.298;47154 B18048.284;47718 B18048.299;47735 B18048.271;47855 B180\
    48.246;44751 B18048.294;47112 B18048.248;47154 B18048.273;47718 B18048.300;47154 B18048.295;47\
    718 B18048.301;47735 B18048.275;47855 B18048.254;47218 B18048.286;47807 B18048.256;47837 B1804\
    8.277;47881 B18048.258;47837 B18048.288;47881 B18048.260;47889 B18048.279;47897 B18048.262"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-1325617) 67108864, degreeTerms% "15916 1;15918 \
    -1;38128 -1;40882 -1;40897 -2;43506 -2;43517 -1;43641 -1;44751 -2;47112 -2;47154 -4;47718 -4;4\
    7735 -2;47855 -2;47218 -1;47807 -1;47837 -2;47881 -2;47889 -1;47897 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-1325617) 67108864, degreeTerms% "15916 1;15918 \
    -1;38128 -1;40882 -1;40897 -2;43506 -2;43517 -1;43641 -1;44751 -2;47112 -2;47154 -4;47718 -4;4\
    7735 -2;47855 -2;47218 -1;47807 -1;47837 -2;47881 -2;47889 -1;47897 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15916 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-432513) 67108864, degreeTerms% "15916 1;15917 -\
    1;43707 -1;44719 -1;44751 -3;47112 -3;47154 -3;47718 -3;47735 -1;47855 -1;44766 -1;47195 -1;47\
    218 -3;47807 -3;47837 -3;47881 -3;47889 -1;47897 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15917 B18048.280;43707 B18048.281;44719 B18048.239;44751 B18048.282;47112 B18048.240;44751 B18\
    048.268;47112 B18048.241;47154 B18048.269;47718 B18048.298;44751 B18048.283;47112 B18048.243;4\
    7154 B18048.284;47718 B18048.299;47154 B18048.270;47718 B18048.322;47735 B18048.271;47855 B180\
    48.246;44766 B18048.285;47195 B18048.255;47218 B18048.286;47807 B18048.256;47218 B18048.276;47\
    807 B18048.257;47837 B18048.277;47881 B18048.258;47218 B18048.287;47807 B18048.259;47837 B1804\
    8.288;47881 B18048.260;47837 B18048.278;47881 B18048.302;47889 B18048.279;47897 B18048.262"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-432513) 67108864, degreeTerms% "15916 1;15917 -\
    1;43707 -1;44719 -1;44751 -3;47112 -3;47154 -3;47718 -3;47735 -1;47855 -1;44766 -1;47195 -1;47\
    218 -3;47807 -3;47837 -3;47881 -3;47889 -1;47897 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 10 of the degree certificate. -/
noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15920 (by decide +kernel))

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-1027017) 67108864, degreeTerms% "15920 1;1\
    5924 -1;38118 -1;40884 -1;40888 -2;43508 -2;43511 -1;43642 -1;44721 -1;47114 -1;47118 -2;4\
    7720 -2;47724 -1;47856 -1;44741 -1;47138 -1;47143 -2;47729 -2;47733 -1;47861 -1;47198 -1;4\
    7810 -1;47814 -2;47883 -2;47886 -1;47898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 10. -/
noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15924 B18048.230;38118 B18048.231;40884 B18048.232;40888 B18048.233;43508 B18048.234;40888 B18\
    048.235;43508 B18048.236;43511 B18048.237;43642 B18048.238;44721 B18048.239;47114 B18048.240;4\
    7118 B18048.241;47720 B18048.298;47118 B18048.243;47720 B18048.299;47724 B18048.322;47856 B180\
    48.246;44741 B18048.247;47138 B18048.248;47143 B18048.249;47729 B18048.300;47143 B18048.251;47\
    729 B18048.301;47733 B18048.323;47861 B18048.254;47198 B18048.255;47810 B18048.256;47814 B1804\
    8.257;47883 B18048.258;47814 B18048.259;47883 B18048.260;47886 B18048.302;47898 B18048.262"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-1027017) 67108864, degreeTerms% "15920 1;1\
    5924 -1;38118 -1;40884 -1;40888 -2;43508 -2;43511 -1;43642 -1;44721 -1;47114 -1;47118 -2;4\
    7720 -2;47724 -1;47856 -1;44741 -1;47138 -1;47143 -2;47729 -2;47733 -1;47861 -1;47198 -1;4\
    7810 -1;47814 -2;47883 -2;47886 -1;47898 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15920 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1998109) 67108864, degreeTerms% "15920 1;1\
    5923 -1;38129 -1;40888 -2;43508 -1;40898 -1;43511 -2;43642 -1;44748 -1;47118 -2;47720 -1;4\
    7151 -1;47724 -2;47856 -1;44762 -1;47143 -2;47729 -1;47162 -1;47733 -2;47861 -1;47216 -1;4\
    7814 -2;47883 -1;47835 -1;47886 -2;47898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15923 B18048.263;38129 B18048.264;40888 B18048.233;40888 B18048.265;43508 B18048.234;40898 B18\
    048.266;43511 B18048.237;43511 B18048.267;43642 B18048.238;44748 B18048.268;47118 B18048.241;4\
    7118 B18048.269;47720 B18048.298;47151 B18048.270;47724 B18048.322;47724 B18048.326;47856 B180\
    48.246;44762 B18048.272;47143 B18048.249;47143 B18048.273;47729 B18048.300;47162 B18048.274;47\
    733 B18048.323;47733 B18048.327;47861 B18048.254;47216 B18048.276;47814 B18048.257;47814 B1804\
    8.277;47883 B18048.258;47835 B18048.278;47886 B18048.302;47886 B18048.325;47898 B18048.262"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-1998109) 67108864, degreeTerms% "15920 1;1\
    5923 -1;38129 -1;40888 -2;43508 -1;40898 -1;43511 -2;43642 -1;44748 -1;47118 -2;47720 -1;4\
    7151 -1;47724 -2;47856 -1;44762 -1;47143 -2;47729 -1;47162 -1;47733 -2;47861 -1;47216 -1;4\
    7814 -2;47883 -1;47835 -1;47886 -2;47898 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

/-- The checked pattern represented by entry 14 of the degree certificate. -/
noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15920 (by decide +kernel))

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-3583963) 67108864, degreeTerms% "15920 1;1\
    5922 -1;43704 -1;44721 -2;47114 -1;44748 -2;47118 -4;47720 -2;47151 -1;47724 -2;47856 -1;4\
    4764 -1;47198 -2;47810 -1;47216 -2;47814 -4;47883 -2;47835 -1;47886 -2;47898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 14. -/
noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15922 B18048.289;43704 B18048.281;44721 B18048.239;44721 B18048.282;47114 B18048.240;44748 B18\
    048.268;47118 B18048.241;47118 B18048.269;47720 B18048.298;44748 B18048.283;47118 B18048.243;4\
    7118 B18048.284;47720 B18048.299;47151 B18048.270;47724 B18048.322;47724 B18048.326;47856 B180\
    48.246;44764 B18048.285;47198 B18048.255;47198 B18048.286;47810 B18048.256;47216 B18048.276;47\
    814 B18048.257;47814 B18048.277;47883 B18048.258;47216 B18048.287;47814 B18048.259;47814 B1804\
    8.288;47883 B18048.260;47835 B18048.278;47886 B18048.302;47886 B18048.325;47898 B18048.262"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15920 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-250533) 8388608, degreeTerms% "15920 1;15921 -\
    1;43719 -1;44741 -2;47138 -1;44762 -2;47143 -4;47729 -2;47162 -1;47733 -2;47861 -1;44764 -1;47\
    198 -2;47810 -1;47216 -2;47814 -4;47883 -2;47835 -1;47886 -2;47898 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15921 B18048.289;43719 B18048.303;44741 B18048.247;44741 B18048.294;47138 B18048.248;44762 B18\
    048.272;47143 B18048.249;47143 B18048.273;47729 B18048.300;44762 B18048.297;47143 B18048.251;4\
    7143 B18048.295;47729 B18048.301;47162 B18048.274;47733 B18048.323;47733 B18048.327;47861 B180\
    48.254;44764 B18048.285;47198 B18048.255;47198 B18048.286;47810 B18048.256;47216 B18048.276;47\
    814 B18048.257;47814 B18048.277;47883 B18048.258;47216 B18048.287;47814 B18048.259;47814 B1804\
    8.288;47883 B18048.260;47835 B18048.278;47886 B18048.302;47886 B18048.325;47898 B18048.262"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18208


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15925 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-834643) 33554432, degreeTerms% "15925 1;15928 -\
    1;38119 -1;40885 -1;40889 -2;43509 -2;43512 -1;43643 -1;44724 -1;47116 -2;47121 -2;47722 -4;47\
    726 -1;47858 -2;44738 -1;47140 -2;47731 -1;47200 -1;47811 -1;47816 -2;47884 -2;47887 -1;47899 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15928 B18048.328;38119 B18048.231;40885 B18048.232;40889 B18048.233;43509 B18048.234;40889 B18\
    048.235;43509 B18048.236;43512 B18048.237;43643 B18048.238;44724 B18048.239;47116 B18048.240;4\
    7121 B18048.241;47722 B18048.298;47121 B18048.243;47722 B18048.299;47726 B18048.322;47858 B180\
    48.246;44738 B18048.247;47116 B18048.329;47140 B18048.249;47722 B18048.330;47140 B18048.251;47\
    722 B18048.331;47731 B18048.323;47858 B18048.332;47200 B18048.255;47811 B18048.256;47816 B1804\
    8.257;47884 B18048.258;47816 B18048.259;47884 B18048.260;47887 B18048.302;47899 B18048.262"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The checked pattern represented by entry 1 of the degree certificate. -/
noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15925 (by decide +kernel))

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-834643) 33554432, degreeTerms% "15925 1;15928 -\
    1;38119 -1;40885 -1;40889 -2;43509 -2;43512 -1;43643 -1;44738 -1;47116 -2;47140 -2;47722 -4;47\
    731 -1;47858 -2;44724 -1;47121 -2;47726 -1;47200 -1;47811 -1;47816 -2;47884 -2;47887 -1;47899 \
    -1"⟩

/-- The checked relabeling witnesses stored with local entry 1. -/
noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15928 B18048.328;38119 B18048.231;40885 B18048.232;40889 B18048.233;43509 B18048.234;40889 B18\
    048.235;43509 B18048.236;43512 B18048.237;43643 B18048.238;44724 B18048.239;47116 B18048.240;4\
    7121 B18048.241;47722 B18048.298;47121 B18048.243;47722 B18048.299;47726 B18048.322;47858 B180\
    48.246;44738 B18048.247;47116 B18048.329;47140 B18048.249;47722 B18048.330;47140 B18048.251;47\
    722 B18048.331;47731 B18048.323;47858 B18048.332;47200 B18048.255;47811 B18048.256;47816 B1804\
    8.257;47884 B18048.258;47816 B18048.259;47884 B18048.260;47887 B18048.302;47899 B18048.262"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15925 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (-1266863) 67108864, degreeTerms% "15925 1;15927 \
    -1;38130 -1;40889 -2;43509 -1;40899 -1;43512 -2;43643 -1;44753 -2;47121 -2;47140 -2;47722 -2;4\
    7155 -2;47726 -2;47731 -2;47858 -2;47219 -1;47816 -2;47884 -1;47838 -1;47887 -2;47899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15927 B18048.263;38130 B18048.264;40889 B18048.233;40889 B18048.333;43509 B18048.234;40899 B18\
    048.266;43512 B18048.237;43512 B18048.334;43643 B18048.238;44753 B18048.268;47121 B18048.241;4\
    7140 B18048.269;47722 B18048.298;47155 B18048.270;47726 B18048.322;47731 B18048.326;47858 B180\
    48.246;44753 B18048.335;47140 B18048.249;47121 B18048.273;47722 B18048.330;47155 B18048.336;47\
    731 B18048.323;47726 B18048.327;47858 B18048.332;47219 B18048.276;47816 B18048.257;47816 B1804\
    8.337;47884 B18048.258;47838 B18048.278;47887 B18048.302;47887 B18048.338;47899 B18048.262"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (-1266863) 67108864, degreeTerms% "15925 1;15927 \
    -1;38130 -1;40889 -2;43509 -1;40899 -1;43512 -2;43643 -1;44753 -2;47121 -2;47140 -2;47722 -2;4\
    7155 -2;47726 -2;47731 -2;47858 -2;47219 -1;47816 -2;47884 -1;47838 -1;47887 -2;47899 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15925 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (-127371) 4194304, degreeTerms% "15925 1;1592\
    6 -1;43709 -1;44724 -1;44738 -1;47116 -1;44753 -2;47121 -2;47140 -2;47722 -2;47155 -1;4772\
    6 -1;47731 -1;47858 -1;44767 -1;47200 -2;47811 -1;47219 -2;47816 -4;47884 -2;47838 -1;4788\
    7 -2;47899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15926 B18048.328;43709 B18048.281;44724 B18048.239;44738 B18048.282;47116 B18048.240;44753 B18\
    048.268;47121 B18048.241;47140 B18048.269;47722 B18048.298;44753 B18048.283;47121 B18048.243;4\
    7140 B18048.284;47722 B18048.299;47155 B18048.270;47726 B18048.322;47731 B18048.326;47858 B180\
    48.246;44767 B18048.285;47200 B18048.255;47200 B18048.339;47811 B18048.256;47219 B18048.276;47\
    816 B18048.257;47816 B18048.337;47884 B18048.258;47219 B18048.287;47816 B18048.259;47816 B1804\
    8.340;47884 B18048.260;47838 B18048.278;47887 B18048.302;47887 B18048.338;47899 B18048.262"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The checked pattern represented by entry 5 of the degree certificate. -/
noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨16383, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15925 (by decide +kernel))

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (-127371) 4194304, degreeTerms% "15925 1;1592\
    6 -1;43709 -1;44738 -1;44724 -1;47116 -1;44753 -2;47140 -2;47121 -2;47722 -2;47155 -1;4773\
    1 -1;47726 -1;47858 -1;44767 -1;47200 -2;47811 -1;47219 -2;47816 -4;47884 -2;47838 -1;4788\
    7 -2;47899 -1"⟩

/-- The checked relabeling witnesses stored with local entry 5. -/
noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15926 B18048.328;43709 B18048.281;44724 B18048.239;44738 B18048.282;47116 B18048.240;44753 B18\
    048.268;47121 B18048.241;47140 B18048.269;47722 B18048.298;44753 B18048.283;47121 B18048.243;4\
    7140 B18048.284;47722 B18048.299;47155 B18048.270;47726 B18048.322;47731 B18048.326;47858 B180\
    48.246;44767 B18048.285;47200 B18048.255;47200 B18048.339;47811 B18048.256;47219 B18048.276;47\
    816 B18048.257;47816 B18048.337;47884 B18048.258;47219 B18048.287;47816 B18048.259;47816 B1804\
    8.340;47884 B18048.260;47838 B18048.278;47887 B18048.302;47887 B18048.338;47899 B18048.262"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask16383.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15929 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-558195) 16777216, degreeTerms% "15929 1;15931 -\
    1;43720 -1;44777 -1;44781 -4;47228 -4;47235 -6;47845 -6;47853 -4;47891 -4;47896 -1;47900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15931 B18048.341;43720 B18048.342;44777 B18048.343;44781 B18048.344;47228 B18048.345;44781 B18\
    048.346;47228 B18048.347;47235 B18048.348;47845 B18048.349;44781 B18048.350;47228 B18048.351;4\
    7235 B18048.352;47845 B18048.353;47235 B18048.354;47845 B18048.355;47853 B18048.356;47891 B180\
    48.357;44781 B18048.358;47228 B18048.359;47235 B18048.360;47845 B18048.361;47235 B18048.362;47\
    845 B18048.363;47853 B18048.364;47891 B18048.365;47235 B18048.366;47845 B18048.367;47853 B1804\
    8.368;47891 B18048.369;47853 B18048.370;47891 B18048.371;47896 B18048.372;47900 B18048.373"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-558195) 16777216, degreeTerms% "15929 1;15931 -\
    1;43720 -1;44777 -1;44781 -4;47228 -4;47235 -6;47845 -6;47853 -4;47891 -4;47896 -1;47900 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The checked pattern represented by entry 8 of the degree certificate. -/
noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15929 (by decide +kernel))

/-- The weighted graph pattern row at local index 8. -/
noncomputable def row8 : WeightedRow := ⟨mkRat (-36225) 8388608, degreeTerms% "15929 1;15930 -1;\
    43727 -1;44781 -2;47228 -1;44792 -3;47235 -6;47845 -3;47246 -3;47853 -6;47891 -3;47863 -1;4789\
    6 -2;47900 -1"⟩

/-- The checked relabeling witnesses stored with local entry 8. -/
noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15930 B18048.374;43727 B18048.375;44781 B18048.344;44781 B18048.376;47228 B18048.345;44792 B18\
    048.377;47235 B18048.348;47235 B18048.378;47845 B18048.349;44792 B18048.379;47235 B18048.352;4\
    7235 B18048.380;47845 B18048.353;47246 B18048.381;47853 B18048.356;47853 B18048.382;47891 B180\
    48.357;44792 B18048.383;47235 B18048.360;47235 B18048.384;47845 B18048.361;47246 B18048.385;47\
    853 B18048.364;47853 B18048.386;47891 B18048.365;47246 B18048.387;47853 B18048.368;47853 B1804\
    8.388;47891 B18048.369;47863 B18048.389;47896 B18048.372;47896 B18048.390;47900 B18048.373"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

/-- The weighted graph pattern row at local index 9. -/
noncomputable def row9 : WeightedRow := ⟨mkRat (-36225) 8388608, degreeTerms% "15929 1;15930 -1;\
    43727 -1;44781 -2;47228 -1;44792 -3;47235 -6;47845 -3;47246 -3;47853 -6;47891 -3;47863 -1;4789\
    6 -2;47900 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 10. -/
noncomputable def row10 : WeightedRow := ⟨mkRat (-36225) 8388608, degreeTerms% "15929 1;1593\
    0 -1;43727 -1;44781 -2;47228 -1;44792 -3;47235 -6;47845 -3;47246 -3;47853 -6;47891 -3;4786\
    3 -1;47896 -2;47900 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The weighted graph pattern row at local index 11. -/
noncomputable def row11 : WeightedRow := ⟨mkRat (-36225) 8388608, degreeTerms% "15929 1;1593\
    0 -1;43727 -1;44781 -2;47228 -1;44792 -3;47235 -6;47845 -3;47246 -3;47853 -6;47891 -3;4786\
    3 -1;47896 -2;47900 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

/-- The checked pattern represented by entry 12 of the degree certificate. -/
noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15932 (by decide +kernel))

/-- The weighted graph pattern row at local index 12. -/
noncomputable def row12 : WeightedRow := ⟨mkRat (-1613315) 67108864, degreeTerms% "15932 1;1\
    5935 -1;43721 -1;44778 -2;47229 -1;44782 -3;47230 -6;47846 -3;47236 -3;47847 -6;47892 -3;4\
    7854 -1;47893 -2;47901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 12. -/
noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15935 B18048.391;43721 B18048.342;44778 B18048.343;44778 B18048.344;47229 B18048.345;44782 B18\
    048.346;47230 B18048.347;47230 B18048.348;47846 B18048.349;44782 B18048.350;47230 B18048.351;4\
    7230 B18048.352;47846 B18048.353;47236 B18048.354;47847 B18048.355;47847 B18048.356;47892 B180\
    48.357;44782 B18048.358;47230 B18048.359;47230 B18048.360;47846 B18048.361;47236 B18048.362;47\
    847 B18048.363;47847 B18048.364;47892 B18048.365;47236 B18048.366;47847 B18048.367;47847 B1804\
    8.368;47892 B18048.369;47854 B18048.370;47893 B18048.371;47893 B18048.372;47901 B18048.373"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

/-- The checked pattern represented by entry 13 of the degree certificate. -/
noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15932 (by decide +kernel))

/-- The weighted graph pattern row at local index 13. -/
noncomputable def row13 : WeightedRow := ⟨mkRat (-27525) 67108864, degreeTerms% "15932 1;15934 -\
    1;43723 -1;44778 -1;44784 -1;47229 -1;44787 -3;47230 -3;47238 -3;47846 -3;47241 -3;47847 -3;47\
    856 -3;47892 -3;47859 -1;47893 -1;47898 -1;47901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 13. -/
noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15934 B18048.392;43723 B18048.393;44778 B18048.343;44784 B18048.376;47229 B18048.345;44787 B18\
    048.394;47230 B18048.347;47238 B18048.378;47846 B18048.349;44787 B18048.395;47230 B18048.351;4\
    7238 B18048.380;47846 B18048.353;47241 B18048.396;47847 B18048.355;47856 B18048.382;47892 B180\
    48.357;44787 B18048.397;47230 B18048.359;47238 B18048.384;47846 B18048.361;47241 B18048.398;47\
    847 B18048.363;47856 B18048.386;47892 B18048.365;47241 B18048.399;47847 B18048.367;47856 B1804\
    8.388;47892 B18048.369;47859 B18048.400;47893 B18048.371;47898 B18048.390;47901 B18048.373"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

/-- The weighted graph pattern row at local index 14. -/
noncomputable def row14 : WeightedRow := ⟨mkRat (-27525) 67108864, degreeTerms% "15932 1;15934 -\
    1;43723 -1;44778 -1;44784 -1;47229 -1;44787 -3;47230 -3;47238 -3;47846 -3;47241 -3;47847 -3;47\
    856 -3;47892 -3;47859 -1;47893 -1;47898 -1;47901 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

/-- The checked pattern represented by entry 15 of the degree certificate. -/
noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15932 (by decide +kernel))

/-- The weighted graph pattern row at local index 15. -/
noncomputable def row15 : WeightedRow := ⟨mkRat (-11347) 1048576, degreeTerms% "15932 1;1593\
    3 -1;43728 -1;44782 -1;44787 -2;47230 -2;47238 -1;47846 -1;44793 -2;47236 -2;47241 -4;4784\
    7 -4;47856 -2;47892 -2;47247 -1;47854 -1;47859 -2;47893 -2;47898 -1;47901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 15. -/
noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15933 B18048.401;43728 B18048.402;44782 B18048.346;44787 B18048.394;47230 B18048.347;44787 B18\
    048.377;47230 B18048.348;47238 B18048.378;47846 B18048.349;44793 B18048.403;47236 B18048.354;4\
    7241 B18048.396;47847 B18048.355;47241 B18048.381;47847 B18048.356;47856 B18048.382;47892 B180\
    48.357;44793 B18048.404;47236 B18048.362;47241 B18048.398;47847 B18048.363;47241 B18048.385;47\
    847 B18048.364;47856 B18048.386;47892 B18048.365;47247 B18048.405;47854 B18048.370;47859 B1804\
    8.400;47893 B18048.371;47859 B18048.389;47893 B18048.372;47898 B18048.390;47901 B18048.373"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows18224


/-- The checked pattern represented by entry 0 of the degree certificate. -/
noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15932 (by decide +kernel))

/-- The weighted graph pattern row at local index 0. -/
noncomputable def row0 : WeightedRow := ⟨mkRat (-11347) 1048576, degreeTerms% "15932 1;15933 -1;\
    43728 -1;44782 -1;44787 -2;47230 -2;47238 -1;47846 -1;44793 -2;47236 -2;47241 -4;47847 -4;4785\
    6 -2;47892 -2;47247 -1;47854 -1;47859 -2;47893 -2;47898 -1;47901 -1"⟩

/-- The checked relabeling witnesses stored with local entry 0. -/
noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15933 B18048.401;43728 B18048.402;44782 B18048.346;44787 B18048.394;47230 B18048.347;44787 B18\
    048.377;47230 B18048.348;47238 B18048.378;47846 B18048.349;44793 B18048.403;47236 B18048.354;4\
    7241 B18048.396;47847 B18048.355;47241 B18048.381;47847 B18048.356;47856 B18048.382;47892 B180\
    48.357;44793 B18048.404;47236 B18048.362;47241 B18048.398;47847 B18048.363;47241 B18048.385;47\
    847 B18048.364;47856 B18048.386;47892 B18048.365;47247 B18048.405;47854 B18048.370;47859 B1804\
    8.400;47893 B18048.371;47859 B18048.389;47893 B18048.372;47898 B18048.390;47901 B18048.373"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

/-- The weighted graph pattern row at local index 1. -/
noncomputable def row1 : WeightedRow := ⟨mkRat (-11347) 1048576, degreeTerms% "15932 1;15933 -1;\
    43728 -1;44782 -1;44787 -2;47230 -2;47238 -1;47846 -1;44793 -2;47236 -2;47241 -4;47847 -4;4785\
    6 -2;47892 -2;47247 -1;47854 -1;47859 -2;47893 -2;47898 -1;47901 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

/-- The checked pattern represented by entry 2 of the degree certificate. -/
noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15936 (by decide +kernel))

/-- The weighted graph pattern row at local index 2. -/
noncomputable def row2 : WeightedRow := ⟨mkRat (186713) 67108864, degreeTerms% "15936 1;1593\
    8 -1;43724 -1;44780 -1;44785 -2;47232 -3;47849 -1;44788 -2;47234 -2;47239 -4;47850 -6;4789\
    4 -2;47242 -1;47852 -1;47857 -2;47895 -3;47902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 2. -/
noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15938 B18048.406;43724 B18048.342;44780 B18048.343;44785 B18048.344;47232 B18048.345;44785 B18\
    048.346;47232 B18048.347;47232 B18048.407;47849 B18048.349;44788 B18048.350;47234 B18048.351;4\
    7239 B18048.352;47850 B18048.353;47239 B18048.354;47850 B18048.355;47850 B18048.408;47894 B180\
    48.357;44788 B18048.358;47234 B18048.359;47239 B18048.360;47850 B18048.361;47239 B18048.362;47\
    850 B18048.363;47850 B18048.409;47894 B18048.365;47242 B18048.366;47852 B18048.367;47857 B1804\
    8.368;47895 B18048.369;47857 B18048.370;47895 B18048.371;47895 B18048.410;47902 B18048.373"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

/-- The weighted graph pattern row at local index 3. -/
noncomputable def row3 : WeightedRow := ⟨mkRat (186713) 67108864, degreeTerms% "15936 1;1593\
    8 -1;43724 -1;44780 -1;44785 -2;47232 -3;47849 -1;44788 -2;47234 -2;47239 -4;47850 -6;4789\
    4 -2;47242 -1;47852 -1;47857 -2;47895 -3;47902 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

/-- The checked pattern represented by entry 4 of the degree certificate. -/
noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15936 (by decide +kernel))

/-- The weighted graph pattern row at local index 4. -/
noncomputable def row4 : WeightedRow := ⟨mkRat (186713) 67108864, degreeTerms% "15936 1;1593\
    8 -1;43724 -1;44785 -2;47232 -3;44780 -1;47849 -1;44788 -2;47239 -4;47850 -6;47234 -2;4789\
    4 -2;47242 -1;47857 -2;47895 -3;47852 -1;47902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 4. -/
noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15938 B18048.406;43724 B18048.342;44780 B18048.343;44785 B18048.344;47232 B18048.345;44785 B18\
    048.346;47232 B18048.347;47232 B18048.407;47849 B18048.349;44788 B18048.350;47234 B18048.351;4\
    7239 B18048.352;47850 B18048.353;47239 B18048.354;47850 B18048.355;47850 B18048.408;47894 B180\
    48.357;44788 B18048.358;47234 B18048.359;47239 B18048.360;47850 B18048.361;47239 B18048.362;47\
    850 B18048.363;47850 B18048.409;47894 B18048.365;47242 B18048.366;47852 B18048.367;47857 B1804\
    8.368;47895 B18048.369;47857 B18048.370;47895 B18048.371;47895 B18048.410;47902 B18048.373"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

/-- The weighted graph pattern row at local index 5. -/
noncomputable def row5 : WeightedRow := ⟨mkRat (186713) 67108864, degreeTerms% "15936 1;1593\
    8 -1;43724 -1;44785 -2;47232 -3;44780 -1;47849 -1;44788 -2;47239 -4;47850 -6;47234 -2;4789\
    4 -2;47242 -1;47857 -2;47895 -3;47852 -1;47902 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

/-- The checked pattern represented by entry 6 of the degree certificate. -/
noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨32767, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15936 (by decide +kernel))

/-- The weighted graph pattern row at local index 6. -/
noncomputable def row6 : WeightedRow := ⟨mkRat (-83563) 8388608, degreeTerms% "15936 1;15937 -1;\
    43729 -1;44788 -4;47234 -2;47239 -4;47850 -4;47894 -1;44794 -1;47242 -4;47852 -2;47857 -4;4789\
    5 -4;47902 -1"⟩

/-- The checked relabeling witnesses stored with local entry 6. -/
noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses%
    "15937 B18048.411;43729 B18048.412;44788 B18048.350;44788 B18048.395;47234 B18048.351;44788 B18\
    048.413;47239 B18048.352;47239 B18048.380;47850 B18048.353;44788 B18048.414;47239 B18048.354;4\
    7239 B18048.396;47850 B18048.355;47234 B18048.381;47850 B18048.408;47850 B18048.415;47894 B180\
    48.357;44794 B18048.416;47242 B18048.366;47242 B18048.399;47852 B18048.367;47242 B18048.417;47\
    857 B18048.368;47857 B18048.388;47895 B18048.369;47242 B18048.418;47857 B18048.370;47857 B1804\
    8.400;47895 B18048.371;47852 B18048.389;47895 B18048.410;47895 B18048.419;47902 B18048.373"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4
      EN.Certificate.ReplayDegreeMaskRows.Size6Mask32767.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_rfl

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

/-- The weighted graph pattern row at local index 7. -/
noncomputable def row7 : WeightedRow := ⟨mkRat (-83563) 8388608, degreeTerms% "15936 1;15937 -1;\
    43729 -1;44788 -4;47234 -2;47239 -4;47850 -4;47894 -1;44794 -1;47242 -4;47852 -2;47857 -4;4789\
    5 -4;47902 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows18224
end
