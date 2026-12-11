/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime2Bin1LeftCertificates
public import LeanPool.Erdos36LowerBound.Regime2Bin1MiddleCertificates
public import LeanPool.Erdos36LowerBound.Regime2Bin1RightCertificates

/-!
# Pure-Kernel Certificate for Regime II Bin 1
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

theorem h_bin1_b2 : checkB2 bin1Data = true := by decide +kernel
theorem h_bin1_numLo : checkNumLo bin1Data bin1NumLo = true := by decide +kernel
theorem h_bin1_ratio : 0 < bin1DenHi ∧ 38058 * bin1DenHi ≤ 100000 * bin1NumLo := by decide +kernel

/-- Consecutive sampling chunks in group 0 of Regime II bin 1. -/
def bin1Group0 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 1023, Int.negSucc 903, bin1Nodes0, Int.ofNat 0),
  (Int.negSucc 903, Int.negSucc 883, bin1Nodes1, Int.ofNat 230011),
  (Int.negSucc 883, Int.negSucc 868, bin1Nodes2, Int.ofNat 1777217),
  (Int.negSucc 868, Int.negSucc 855, bin1Nodes3, Int.ofNat 833816),
  (Int.negSucc 855, Int.negSucc 841, bin1Nodes4, Int.ofNat 1033136),
  (Int.negSucc 841, Int.negSucc 825, bin1Nodes5, Int.ofNat 1873526),
  (Int.negSucc 825, Int.negSucc 812, bin1Nodes6, Int.ofNat 1316162),
  (Int.negSucc 812, Int.negSucc 804, bin1Nodes7, Int.ofNat 200593),
  (Int.negSucc 804, Int.negSucc 796, bin1Nodes8, Int.ofNat 182330),
  (Int.negSucc 796, Int.negSucc 788, bin1Nodes9, Int.ofNat 193637),
  (Int.negSucc 788, Int.negSucc 775, bin1Nodes10, Int.ofNat 1279953),
  (Int.negSucc 775, Int.negSucc 760, bin1Nodes11, Int.ofNat 1735968),
  (Int.negSucc 760, Int.negSucc 752, bin1Nodes12, Int.ofNat 234213),
  (Int.negSucc 752, Int.negSucc 744, bin1Nodes13, Int.ofNat 225451),
  (Int.negSucc 744, Int.negSucc 736, bin1Nodes14, Int.ofNat 225637),
  (Int.negSucc 736, Int.negSucc 728, bin1Nodes15, Int.ofNat 233626),
  (Int.negSucc 728, Int.negSucc 713, bin1Nodes16, Int.ofNat 1733720),
  (Int.negSucc 713, Int.negSucc 703, bin1Nodes17, Int.ofNat 671039),
  (Int.negSucc 703, Int.negSucc 695, bin1Nodes18, Int.ofNat 239693),
  (Int.negSucc 695, Int.negSucc 687, bin1Nodes19, Int.ofNat 236277)
]
theorem h_bin1_g0_ok : ∀ c ∈ bin1Group0, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c0
  · exact h_bin1_c1
  · exact h_bin1_c2
  · exact h_bin1_c3
  · exact h_bin1_c4
  · exact h_bin1_c5
  · exact h_bin1_c6
  · exact h_bin1_c7
  · exact h_bin1_c8
  · exact h_bin1_c9
  · exact h_bin1_c10
  · exact h_bin1_c11
  · exact h_bin1_c12
  · exact h_bin1_c13
  · exact h_bin1_c14
  · exact h_bin1_c15
  · exact h_bin1_c16
  · exact h_bin1_c17
  · exact h_bin1_c18
  · exact h_bin1_c19

/-- Consecutive sampling chunks in group 1 of Regime II bin 1. -/
def bin1Group1 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 687, Int.negSucc 679, bin1Nodes20, Int.ofNat 237425),
  (Int.negSucc 679, Int.negSucc 671, bin1Nodes21, Int.ofNat 241924),
  (Int.negSucc 671, Int.negSucc 659, bin1Nodes22, Int.ofNat 1097907),
  (Int.negSucc 659, Int.negSucc 650, bin1Nodes23, Int.ofNat 458585),
  (Int.negSucc 650, Int.negSucc 642, bin1Nodes24, Int.ofNat 241681),
  (Int.negSucc 642, Int.negSucc 634, bin1Nodes25, Int.ofNat 238393),
  (Int.negSucc 634, Int.negSucc 626, bin1Nodes26, Int.ofNat 238221),
  (Int.negSucc 626, Int.negSucc 618, bin1Nodes27, Int.ofNat 241141),
  (Int.negSucc 618, Int.negSucc 610, bin1Nodes28, Int.ofNat 244889),
  (Int.negSucc 610, Int.negSucc 598, bin1Nodes29, Int.ofNat 1097945),
  (Int.negSucc 598, Int.negSucc 590, bin1Nodes30, Int.ofNat 244267),
  (Int.negSucc 590, Int.negSucc 582, bin1Nodes31, Int.ofNat 241358),
  (Int.negSucc 582, Int.negSucc 574, bin1Nodes32, Int.ofNat 240243),
  (Int.negSucc 574, Int.negSucc 566, bin1Nodes33, Int.ofNat 241845),
  (Int.negSucc 566, Int.negSucc 558, bin1Nodes34, Int.ofNat 244934),
  (Int.negSucc 558, Int.negSucc 549, bin1Nodes35, Int.ofNat 460048),
  (Int.negSucc 549, Int.negSucc 540, bin1Nodes36, Int.ofNat 459134),
  (Int.negSucc 540, Int.negSucc 532, bin1Nodes37, Int.ofNat 243387),
  (Int.negSucc 532, Int.negSucc 524, bin1Nodes38, Int.ofNat 241253),
  (Int.negSucc 524, Int.negSucc 516, bin1Nodes39, Int.ofNat 241857)
]
theorem h_bin1_g1_ok : ∀ c ∈ bin1Group1, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c20
  · exact h_bin1_c21
  · exact h_bin1_c22
  · exact h_bin1_c23
  · exact h_bin1_c24
  · exact h_bin1_c25
  · exact h_bin1_c26
  · exact h_bin1_c27
  · exact h_bin1_c28
  · exact h_bin1_c29
  · exact h_bin1_c30
  · exact h_bin1_c31
  · exact h_bin1_c32
  · exact h_bin1_c33
  · exact h_bin1_c34
  · exact h_bin1_c35
  · exact h_bin1_c36
  · exact h_bin1_c37
  · exact h_bin1_c38
  · exact h_bin1_c39

/-- Consecutive sampling chunks in group 2 of Regime II bin 1. -/
def bin1Group2 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 516, Int.negSucc 508, bin1Nodes40, Int.ofNat 245189),
  (Int.negSucc 508, Int.negSucc 497, bin1Nodes41, Int.ofNat 889008),
  (Int.negSucc 497, Int.negSucc 487, bin1Nodes42, Int.ofNat 676303),
  (Int.negSucc 487, Int.negSucc 479, bin1Nodes43, Int.ofNat 246036),
  (Int.negSucc 479, Int.negSucc 471, bin1Nodes44, Int.ofNat 242561),
  (Int.negSucc 471, Int.negSucc 463, bin1Nodes45, Int.ofNat 242387),
  (Int.negSucc 463, Int.negSucc 455, bin1Nodes46, Int.ofNat 246345),
  (Int.negSucc 455, Int.negSucc 445, bin1Nodes47, Int.ofNat 679510),
  (Int.negSucc 445, Int.negSucc 431, bin1Nodes48, Int.ofNat 1535515),
  (Int.negSucc 431, Int.negSucc 423, bin1Nodes49, Int.ofNat 246372),
  (Int.negSucc 423, Int.negSucc 415, bin1Nodes50, Int.ofNat 242292),
  (Int.negSucc 415, Int.negSucc 407, bin1Nodes51, Int.ofNat 245153),
  (Int.negSucc 407, Int.negSucc 399, bin1Nodes52, Int.ofNat 254881),
  (Int.negSucc 399, Int.negSucc 383, bin1Nodes53, Int.ofNat 1986943),
  (Int.negSucc 383, Int.negSucc 373, bin1Nodes54, Int.ofNat 681843),
  (Int.negSucc 373, Int.negSucc 365, bin1Nodes55, Int.ofNat 243286),
  (Int.negSucc 365, Int.negSucc 357, bin1Nodes56, Int.ofNat 256441),
  (Int.negSucc 357, Int.negSucc 349, bin1Nodes57, Int.ofNat 302069),
  (Int.negSucc 349, Int.negSucc 333, bin1Nodes58, Int.ofNat 2211247),
  (Int.negSucc 333, Int.negSucc 321, bin1Nodes59, Int.ofNat 1215723)
]
theorem h_bin1_g2_ok : ∀ c ∈ bin1Group2, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c40
  · exact h_bin1_c41
  · exact h_bin1_c42
  · exact h_bin1_c43
  · exact h_bin1_c44
  · exact h_bin1_c45
  · exact h_bin1_c46
  · exact h_bin1_c47
  · exact h_bin1_c48
  · exact h_bin1_c49
  · exact h_bin1_c50
  · exact h_bin1_c51
  · exact h_bin1_c52
  · exact h_bin1_c53
  · exact h_bin1_c54
  · exact h_bin1_c55
  · exact h_bin1_c56
  · exact h_bin1_c57
  · exact h_bin1_c58
  · exact h_bin1_c59

/-- Consecutive sampling chunks in group 3 of Regime II bin 1. -/
def bin1Group3 : List (Int × Int × List Int × Int) := [
  (Int.negSucc 321, Int.negSucc 313, bin1Nodes60, Int.ofNat 255650),
  (Int.negSucc 313, Int.negSucc 305, bin1Nodes61, Int.ofNat 434167),
  (Int.negSucc 305, Int.negSucc 291, bin1Nodes62, Int.ofNat 4566039),
  (Int.negSucc 291, Int.negSucc 223, bin1Nodes63, Int.ofNat 607682913),
  (Int.negSucc 223, Int.negSucc 63, bin1Nodes64, Int.ofNat 4923567684),
  (Int.negSucc 63, Int.negSucc 6, bin1Nodes65, Int.ofNat 540430515),
  (Int.negSucc 6, Int.ofNat 7, bin1Nodes66, Int.ofNat 759089),
  (Int.ofNat 7, Int.ofNat 96, bin1Nodes67, Int.ofNat 4280297899),
  (Int.ofNat 96, Int.ofNat 448, bin1Nodes68, Int.ofNat 57256864460),
  (Int.ofNat 448, Int.ofNat 514, bin1Nodes69, Int.ofNat 1099902313),
  (Int.ofNat 514, Int.ofNat 526, bin1Nodes70, Int.ofNat 3000949),
  (Int.ofNat 526, Int.ofNat 534, bin1Nodes71, Int.ofNat 227724),
  (Int.ofNat 534, Int.ofNat 543, bin1Nodes72, Int.ofNat 558663),
  (Int.ofNat 543, Int.ofNat 551, bin1Nodes73, Int.ofNat 430639),
  (Int.ofNat 551, Int.ofNat 559, bin1Nodes74, Int.ofNat 476960),
  (Int.ofNat 559, Int.ofNat 567, bin1Nodes75, Int.ofNat 369601),
  (Int.ofNat 567, Int.ofNat 575, bin1Nodes76, Int.ofNat 339286),
  (Int.ofNat 575, Int.ofNat 583, bin1Nodes77, Int.ofNat 217847),
  (Int.ofNat 583, Int.ofNat 591, bin1Nodes78, Int.ofNat 217349),
  (Int.ofNat 591, Int.ofNat 604, bin1Nodes79, Int.ofNat 1403148)
]
theorem h_bin1_g3_ok : ∀ c ∈ bin1Group3, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c60
  · exact h_bin1_c61
  · exact h_bin1_c62
  · exact h_bin1_c63
  · exact h_bin1_c64
  · exact h_bin1_c65
  · exact h_bin1_c66
  · exact h_bin1_c67
  · exact h_bin1_c68
  · exact h_bin1_c69
  · exact h_bin1_c70
  · exact h_bin1_c71
  · exact h_bin1_c72
  · exact h_bin1_c73
  · exact h_bin1_c74
  · exact h_bin1_c75
  · exact h_bin1_c76
  · exact h_bin1_c77
  · exact h_bin1_c78
  · exact h_bin1_c79

/-- Consecutive sampling chunks in group 4 of Regime II bin 1. -/
def bin1Group4 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 604, Int.ofNat 620, bin1Nodes80, Int.ofNat 2124894),
  (Int.ofNat 620, Int.ofNat 628, bin1Nodes81, Int.ofNat 263537),
  (Int.ofNat 628, Int.ofNat 636, bin1Nodes82, Int.ofNat 224216),
  (Int.ofNat 636, Int.ofNat 644, bin1Nodes83, Int.ofNat 223944),
  (Int.ofNat 644, Int.ofNat 654, bin1Nodes84, Int.ofNat 687126),
  (Int.ofNat 654, Int.ofNat 670, bin1Nodes85, Int.ofNat 2036248),
  (Int.ofNat 670, Int.ofNat 680, bin1Nodes86, Int.ofNat 686264),
  (Int.ofNat 680, Int.ofNat 688, bin1Nodes87, Int.ofNat 222127),
  (Int.ofNat 688, Int.ofNat 696, bin1Nodes88, Int.ofNat 212771),
  (Int.ofNat 696, Int.ofNat 704, bin1Nodes89, Int.ofNat 229223),
  (Int.ofNat 704, Int.ofNat 720, bin1Nodes90, Int.ofNat 1977657),
  (Int.ofNat 720, Int.ofNat 733, bin1Nodes91, Int.ofNat 1297998),
  (Int.ofNat 733, Int.ofNat 741, bin1Nodes92, Int.ofNat 191728),
  (Int.ofNat 741, Int.ofNat 749, bin1Nodes93, Int.ofNat 176813),
  (Int.ofNat 749, Int.ofNat 757, bin1Nodes94, Int.ofNat 195845),
  (Int.ofNat 757, Int.ofNat 772, bin1Nodes95, Int.ofNat 1736335),
  (Int.ofNat 772, Int.ofNat 787, bin1Nodes96, Int.ofNat 1687919),
  (Int.ofNat 787, Int.ofNat 795, bin1Nodes97, Int.ofNat 118985),
  (Int.ofNat 795, Int.ofNat 803, bin1Nodes98, Int.ofNat 71959),
  (Int.ofNat 803, Int.ofNat 811, bin1Nodes99, Int.ofNat 96001)
]
theorem h_bin1_g4_ok : ∀ c ∈ bin1Group4, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c80
  · exact h_bin1_c81
  · exact h_bin1_c82
  · exact h_bin1_c83
  · exact h_bin1_c84
  · exact h_bin1_c85
  · exact h_bin1_c86
  · exact h_bin1_c87
  · exact h_bin1_c88
  · exact h_bin1_c89
  · exact h_bin1_c90
  · exact h_bin1_c91
  · exact h_bin1_c92
  · exact h_bin1_c93
  · exact h_bin1_c94
  · exact h_bin1_c95
  · exact h_bin1_c96
  · exact h_bin1_c97
  · exact h_bin1_c98
  · exact h_bin1_c99

/-- Consecutive sampling chunks in group 5 of Regime II bin 1. -/
def bin1Group5 : List (Int × Int × List Int × Int) := [
  (Int.ofNat 811, Int.ofNat 822, bin1Nodes100, Int.ofNat 822826),
  (Int.ofNat 822, Int.ofNat 838, bin1Nodes101, Int.ofNat 1932803),
  (Int.ofNat 838, Int.ofNat 854, bin1Nodes102, Int.ofNat 1137955),
  (Int.ofNat 854, Int.ofNat 870, bin1Nodes103, Int.ofNat 774157),
  (Int.ofNat 870, Int.ofNat 886, bin1Nodes104, Int.ofNat 1839839),
  (Int.ofNat 886, Int.ofNat 908, bin1Nodes105, Int.ofNat 181429),
  (Int.ofNat 908, Int.ofNat 1024, bin1Nodes106, Int.ofNat 0)
]
theorem h_bin1_g5_ok : ∀ c ∈ bin1Group5, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
  intro c hc
  simp only [bin1Group5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h_bin1_c100
  · exact h_bin1_c101
  · exact h_bin1_c102
  · exact h_bin1_c103
  · exact h_bin1_c104
  · exact h_bin1_c105
  · exact h_bin1_c106

/-- Assembled sampling chunks for Regime II bin 1. -/
def bin1Chunks : List (Int × Int × List Int × Int) := bin1Group0 ++ (bin1Group1 ++ (bin1Group2
  ++ (bin1Group3 ++ (bin1Group4 ++ (bin1Group5)))))

theorem h_bin1_chunks_ok : ∀ c ∈ bin1Chunks, checkChunk bin1Data c.1 c.2.1 c.2.2.1 c.2.2.2 =
  true := by
  intro c hc
  simp only [bin1Chunks, List.mem_append] at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5
  · exact h_bin1_g0_ok c h0
  · exact h_bin1_g1_ok c h1
  · exact h_bin1_g2_ok c h2
  · exact h_bin1_g3_ok c h3
  · exact h_bin1_g4_ok c h4
  · exact h_bin1_g5_ok c h5

theorem h_bin1_g0_chain : checkGroupChain (Int.negSucc 1023) (Int.negSucc 687) bin1Group0 =
  true := by decide +kernel
theorem h_bin1_g0_sum : sumGroupBounds bin1Group0 = Int.ofNat 14456005 := by decide +kernel
theorem h_bin1_g1_chain : checkGroupChain (Int.negSucc 687) (Int.negSucc 516) bin1Group1 = true :=
  by decide +kernel
theorem h_bin1_g1_sum : sumGroupBounds bin1Group1 = Int.ofNat 7196437 := by decide +kernel
theorem h_bin1_g2_chain : checkGroupChain (Int.negSucc 516) (Int.negSucc 321) bin1Group2 = true :=
  by decide +kernel
theorem h_bin1_g2_sum : sumGroupBounds bin1Group2 = Int.ofNat 12889104 := by decide +kernel
theorem h_bin1_g3_chain : checkGroupChain (Int.negSucc 321) (Int.ofNat 604) bin1Group3 = true :=
  by decide +kernel
theorem h_bin1_g3_sum : sumGroupBounds bin1Group3 = Int.ofNat 68722002895 := by decide +kernel
theorem h_bin1_g4_chain : checkGroupChain (Int.ofNat 604) (Int.ofNat 811) bin1Group4 = true := by
  decide
theorem h_bin1_g4_sum : sumGroupBounds bin1Group4 = Int.ofNat 14461590 := by decide +kernel
theorem h_bin1_g5_chain : checkGroupChain (Int.ofNat 811) (Int.ofNat 1024) bin1Group5 = true := by
  decide
theorem h_bin1_g5_sum : sumGroupBounds bin1Group5 = Int.ofNat 6689009 := by decide +kernel

theorem h_bin1_chain : checkGroupChain (-2 * D2) (2 * D2) bin1Chunks = true := by
  unfold bin1Chunks
  refine checkGroupChain_append _ (Int.negSucc 687) _ _ _ h_bin1_g0_chain ?_
  refine checkGroupChain_append _ (Int.negSucc 516) _ _ _ h_bin1_g1_chain ?_
  refine checkGroupChain_append _ (Int.negSucc 321) _ _ _ h_bin1_g2_chain ?_
  refine checkGroupChain_append _ (Int.ofNat 604) _ _ _ h_bin1_g3_chain ?_
  refine checkGroupChain_append _ (Int.ofNat 811) _ _ _ h_bin1_g4_chain ?_
  exact h_bin1_g5_chain

theorem h_bin1_sum : sumGroupBounds bin1Chunks = bin1DenHi := by
  unfold bin1Chunks
  simp only [sumGroupBounds_append, h_bin1_g0_sum , h_bin1_g1_sum , h_bin1_g2_sum , h_bin1_g3_sum ,
    h_bin1_g4_sum , h_bin1_g5_sum]
  decide

end Erdos36.Regime2Bin1Cert
