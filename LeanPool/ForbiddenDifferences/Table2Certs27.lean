/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

/-!
# Branch-and-Bound Certificates for Table2 (Part 27)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c67_0 : NatCert :=
  (.leaf [0x7f7d028183654704302c0229270279210f03367c180376740254264403, 0x1f5302])

private theorem ok_Table2_c67_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xab250002000180090004112c281008000 9 t_Table2_c67_0 = true := by
  decide

private def t_Table2_c67_1 : NatCert :=
  (.leaf [0x1f83654704817d530329270279210f035e367c1804266e023076023e01, 0x7f01])

private theorem ok_Table2_c67_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xab240402040080080404102c281008000 9 t_Table2_c67_1 = true := by
  decide

private def t_Table2_c67_2 : NatCert :=
  (.leaf [0x7f011f8365470481537d03187c02292702361a3003545a3e440479210f03])

private theorem ok_Table2_c67_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xab2000020041800904041028285008000 9 t_Table2_c67_2 = true := by
  decide

private def t_Table2_c67_3 : NatCert :=
  (.leaf [0x1f0181837f7d0447655329047c185e03792102804c76030f0e02403e02])

private theorem ok_Table2_c67_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb240002040081081400002028100c000 9 t_Table2_c67_3 = true := by
  decide

private def t_Table2_c67_4 : NatCert :=
  (.leaf [0x81837d032947655304365e7c18041f7f0f03792127034c3076030e6e02])

private theorem ok_Table2_c67_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xab240402040081080004102828100c000 9 t_Table2_c67_4 = true := by
  decide

private def t_Table2_c67_5 : NatCert :=
  (.leaf [0x1f654753047d7c02625e0229270279210f03181402404402804c7603, 0x817f8303])

private theorem ok_Table2_c67_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb2400024400810910000028281108000 9 t_Table2_c67_5 = true := by
  decide

private def t_Table2_c67_6 : NatCert :=
  (.leaf [
    0x5e6e68620481837d035329476504807c76037f1f0f0379212703,
    0x224c405004365a3032045444384a04140e1a1804])

private theorem ok_Table2_c67_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb240412444191491014502868510c000 10 t_Table2_c67_6 = true := by
  decide

private def t_Table2_c67_7 : NatCert :=
  .branch 44 t_Table2_c67_5 t_Table2_c67_6

private theorem ok_Table2_c67_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb240412444191491014512868510c000 10 t_Table2_c67_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb240412444191491000002828110c000)
    (m2 := 0xbb2404124400810910000028281108000)
    (m3 := 0xbb2400024400810910000028281108000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_5 ok_Table2_c67_6

private def t_Table2_c67_8 : NatCert :=
  .branch 62 t_Table2_c67_4 t_Table2_c67_7

private theorem ok_Table2_c67_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb240412444191491414512868510c000 10 t_Table2_c67_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb240412444181080004102868510c000)
    (m2 := 0xbb240402040081080004102828100c000)
    (m3 := 0xab240402040081080004102828100c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_4 ok_Table2_c67_7

private def t_Table2_c67_9 : NatCert :=
  .branch 38 t_Table2_c67_3 t_Table2_c67_8

private theorem ok_Table2_c67_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb240412444191491414512c68510c000 10 t_Table2_c67_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb240412444191491400002028100c000)
    (m2 := 0xbb240412440081081400002028100c000)
    (m3 := 0xbb240002040081081400002028100c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_3 ok_Table2_c67_8

private def t_Table2_c67_10 : NatCert :=
  .branch 116 t_Table2_c67_2 t_Table2_c67_9

private theorem ok_Table2_c67_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb250412444191491414512c68510c000 10 t_Table2_c67_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xab200002044191491414512c68510c000)
    (m2 := 0xab200002004180090414512c68510c000)
    (m3 := 0xab200002004180090404102828510c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_2 ok_Table2_c67_9

private def t_Table2_c67_11 : NatCert :=
  .branch 86 t_Table2_c67_1 t_Table2_c67_10

private theorem ok_Table2_c67_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb250412444591491414512c68510c000 10 t_Table2_c67_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb250402040080081414512c68510c000)
    (m2 := 0xab240402040080080404102c28510c000)
    (m3 := 0xab240402040080080404102c281008000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_1 ok_Table2_c67_10

private def t_Table2_c67_12 : NatCert :=
  .branch 92 t_Table2_c67_0 t_Table2_c67_11

private theorem ok_Table2_c67_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb250412454591491414512c68510c000 10 t_Table2_c67_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb250002000180091414512c68510c000)
    (m2 := 0xab250002000180090004112c68510c000)
    (m3 := 0xab250002000180090004112c281008000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_0 ok_Table2_c67_11

private def t_Table2_c67_13 : NatCert :=
  (.leaf [0x0501210b27031f090f03042329476504300118011a3638035e6802807602])

private theorem ok_Table2_c67_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100400120400000800141028a85008a28 9 t_Table2_c67_13 = true := by
  decide

private def t_Table2_c67_14 : NatCert :=
  (.leaf [0x36187c035e5f0205410217110b27046b81023076028038021a6802797302])

private theorem ok_Table2_c67_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312480900c00000020141008005820820 9 t_Table2_c67_14 = true := by
  decide

private def t_Table2_c67_15 : NatCert :=
  (.leaf [0x6d7f020f7309790430011a3638035e680243494703807c76036b2f02, 0x670302])

private theorem ok_Table2_c67_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x192482980400002880141800004008208 9 t_Table2_c67_15 = true := by
  decide

private def t_Table2_c67_16 : NatCert :=
  (.leaf [0x80016773027c18026d7f79270443495f035e68021a363803307602813b02])

private theorem ok_Table2_c67_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482180c00002080941008005000000 9 t_Table2_c67_16 = true := by
  decide

private def t_Table2_c67_17 : NatCert :=
  (.leaf [0x27112103300118010f0903030b2f296b041a3638037c8076035e6802, 0x435302])

private theorem ok_Table2_c67_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110400900400800080141828205028a08 9 t_Table2_c67_17 = true := by
  decide

private def t_Table2_c67_18 : NatCert :=
  (.leaf [0x416b23032f81113b04797f02270b0903367c18031a8038033076025e6802, 0x2901])

private theorem ok_Table2_c67_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392400900400000020941828805020a00 9 t_Table2_c67_18 = true := by
  decide

private def t_Table2_c67_19 : NatCert :=
  (.leaf [
    0x4781653b040f797f036d730309045e367c18041a803803307602676802,
    0x5f416b4304292f0b53042711212304])

private theorem ok_Table2_c67_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924829a0c008008a0941828a05028a08 10 t_Table2_c67_19 = true := by
  decide

private def t_Table2_c67_20 : NatCert :=
  .branch 73 t_Table2_c67_18 t_Table2_c67_19

private theorem ok_Table2_c67_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924829a0c008028a0941828a05028a08 10 t_Table2_c67_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3924829a0c00000020941828a05028a08)
    (m2 := 0x392400900400000020941828805028a08)
    (m3 := 0x392400900400000020941828805020a00) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_18 ok_Table2_c67_19

private def t_Table2_c67_21 : NatCert :=
  .branch 131 t_Table2_c67_17 t_Table2_c67_20

private theorem ok_Table2_c67_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb924829a0c008028a0941828a05028a08 10 t_Table2_c67_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1104029a0c008028a0941828a05028a08)
    (m2 := 0x1104009004008028a0941828a05028a08)
    (m3 := 0x110400900400800080141828a05028a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_17 ok_Table2_c67_20

private def t_Table2_c67_22 : NatCert :=
  .branch 5 t_Table2_c67_16 t_Table2_c67_21

private theorem ok_Table2_c67_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb924829a0c008028a0941828a05028a28 10 t_Table2_c67_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb924829a0c008028a0941828a05000000)
    (m2 := 0xb924829a0c008028a0941008005000000)
    (m3 := 0xb924829a0c00002080941008005000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_16 ok_Table2_c67_21

private def t_Table2_c67_23 : NatCert :=
  .branch 23 t_Table2_c67_15 t_Table2_c67_22

private theorem ok_Table2_c67_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb924829a0c008028a0941828a05828a28 10 t_Table2_c67_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb924829a0c008028a0941800004008208)
    (m2 := 0xb924829a0c00802880141800004008208)
    (m3 := 0xb92482980400002880141800004008208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_15 ok_Table2_c67_22

private def t_Table2_c67_24 : NatCert :=
  .branch 31 t_Table2_c67_14 t_Table2_c67_23

private theorem ok_Table2_c67_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb924829a0c008028a0941828a85828a28 10 t_Table2_c67_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb924829a0c008028a0941008005820a28)
    (m2 := 0xb924829a0c00000020141008005820820)
    (m3 := 0xb92480900c00000020141008005820820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_14 ok_Table2_c67_23

private def t_Table2_c67_25 : NatCert :=
  .branch 125 t_Table2_c67_13 t_Table2_c67_24

private theorem ok_Table2_c67_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb24829a0c008028a0941828a85828a28 10 t_Table2_c67_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004001a0c008028a0941828a85828a28)
    (m2 := 0x1004001204000008a0941828a85828a28)
    (m3 := 0x100400120400000800141028a85828a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_13 ok_Table2_c67_24

private def t_Table2_c67_26 : NatCert :=
  (.leaf [0x1f0105210b0f0403270903232947650418013630021a5444035a3e5c03])

private theorem ok_Table2_c67_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20141000904041028a85008a28 9 t_Table2_c67_26 = true := by
  decide

private def t_Table2_c67_27 : NatCert :=
  (.leaf [0x53014344025a3002271121030f0903030b2f296b045436187c041a3e5c03])

private theorem ok_Table2_c67_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000800141800184041828205028a08 9 t_Table2_c67_27 = true := by
  decide

private def t_Table2_c67_28 : NatCert :=
  (.leaf [0x5f010b016b05410330011a4402171181035a3e5c035436187c04274f7903])

private theorem ok_Table2_c67_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212000800941080124041008005820820 9 t_Table2_c67_28 = true := by
  decide

private def t_Table2_c67_29 : NatCert :=
  (.leaf [0x216702276d030904790f7f0344015a3002236b021a3e5c0336187c033b01])

private theorem ok_Table2_c67_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92002880140000104841008a05008208 9 t_Table2_c67_29 = true := by
  decide

private def t_Table2_c67_30 : NatCert :=
  (.leaf [0x473b41032f30021a44025a3e5c035418367c040f036703817f02, 0x290b020517112304])

private theorem ok_Table2_c67_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x290000080141000924841820805828828 9 t_Table2_c67_30 = true := by
  decide

private def t_Table2_c67_31 : NatCert :=
  (.leaf [
    0x2f11813b042149670304276d797f045a30024344025436187c041a3e5c03,
    0x6b6529470417415f2304050f090b04])

private theorem ok_Table2_c67_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a09410029a4841828a05828a28 10 t_Table2_c67_31 = true := by
  decide

private def t_Table2_c67_32 : NatCert :=
  .branch 79 t_Table2_c67_30 t_Table2_c67_31

private theorem ok_Table2_c67_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a09410829a4841828a05828a28 10 t_Table2_c67_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a0141000924841828a05828a28)
    (m2 := 0x290000080141000924841820805828a28)
    (m3 := 0x290000080141000924841820805828828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_30 ok_Table2_c67_31

private def t_Table2_c67_33 : NatCert :=
  .branch 83 t_Table2_c67_29 t_Table2_c67_32

private theorem ok_Table2_c67_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a09418829a4841828a05828a28 10 t_Table2_c67_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292002880140000104841828a05828a28)
    (m2 := 0x92002880140000104841008a05828a28)
    (m3 := 0x92002880140000104841008a05008208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_29 ok_Table2_c67_32

private def t_Table2_c67_34 : NatCert :=
  .branch 31 t_Table2_c67_28 t_Table2_c67_33

private theorem ok_Table2_c67_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2920028a09418829a4841828a85828a28 10 t_Table2_c67_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2920028a09418829a4841008005820a28)
    (m2 := 0x2920028a0941080124041008005820820)
    (m3 := 0x292000800941080124041008005820820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_28 ok_Table2_c67_33

private def t_Table2_c67_35 : NatCert :=
  .branch 131 t_Table2_c67_27 t_Table2_c67_34

private theorem ok_Table2_c67_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa920028a09418829a4841828a85828a28 10 t_Table2_c67_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x100028a09418829a4841828a85828a28)
    (m2 := 0x100008001418029a4841828a85828a28)
    (m3 := 0x10000800141800184041828a85828a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_27 ok_Table2_c67_34

private def t_Table2_c67_36 : NatCert :=
  .branch 125 t_Table2_c67_26 t_Table2_c67_35

private theorem ok_Table2_c67_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xab20028a09418829a4841828a85828a28 10 t_Table2_c67_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa09418829a4841828a85828a28)
    (m2 := 0x201410009a4841828a85828a28)
    (m3 := 0x20141000904041028a85828a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_26 ok_Table2_c67_35

private def t_Table2_c67_37 : NatCert :=
  (.leaf [0x3001270309032f295303436b020b0f211104365e1803266e027c76023e01])

private theorem ok_Table2_c67_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1040480040080008404182c201028a08 9 t_Table2_c67_37 = true := by
  decide

private def t_Table2_c67_38 : NatCert :=
  (.leaf [0x5311024c5e020943020b2f6b2904180e025c403e03807c76030f210303])

private theorem ok_Table2_c67_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040080050081009400082020102ca08 9 t_Table2_c67_38 = true := by
  decide

private def t_Table2_c67_39 : NatCert :=
  (.leaf [0x5311022743090318015430362c040f2103030b2f296b040844027c7602])

private theorem ok_Table2_c67_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10400800001800180041928201028b08 9 t_Table2_c67_39 = true := by
  decide

private def t_Table2_c67_40 : NatCert :=
  (.leaf [0x4c625e032709024353020b292f6b044044020f210303807c7603181402, 0x1101])

private theorem ok_Table2_c67_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110400804400810190000828201128a08 9 t_Table2_c67_40 = true := by
  decide

private def t_Table2_c67_41 : NatCert :=
  (.leaf [0x3e80383204446e684a04274309031153020f2103030b2f296b04307602, 0x6201])

private theorem ok_Table2_c67_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100404904000804184105828200028a08 9 t_Table2_c67_41 = true := by
  decide

private def t_Table2_c67_42 : NatCert :=
  (.leaf [
    0x5e4c402204683e446204115302807c76030b2f296b0427210303,
    0x1a383654043214305a040f094303084a6e0e04])

private theorem ok_Table2_c67_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490444181419414582860412cb08 10 t_Table2_c67_42 = true := by
  decide

private def t_Table2_c67_43 : NatCert :=
  .branch 24 t_Table2_c67_41 t_Table2_c67_42

private theorem ok_Table2_c67_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490444181419414582860512cb08 10 t_Table2_c67_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110404904441814194145828200028a08)
    (m2 := 0x110404904441804184105828200028a08)
    (m3 := 0x110404904000804184105828200028a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_41 ok_Table2_c67_42

private def t_Table2_c67_44 : NatCert :=
  .branch 44 t_Table2_c67_40 t_Table2_c67_43

private theorem ok_Table2_c67_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490444181419414592860512cb08 10 t_Table2_c67_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11040490444181419000082820112cb08)
    (m2 := 0x110404904400810190000828201128a08)
    (m3 := 0x110400804400810190000828201128a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_40 ok_Table2_c67_43

private def t_Table2_c67_45 : NatCert :=
  .branch 92 t_Table2_c67_39 t_Table2_c67_44

private theorem ok_Table2_c67_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490454181419414592860512cb08 10 t_Table2_c67_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11040080000180019414592860512cb08)
    (m2 := 0x1040080000180018004192860512cb08)
    (m3 := 0x10400800001800180041928201028b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_39 ok_Table2_c67_44

private def t_Table2_c67_46 : NatCert :=
  .branch 38 t_Table2_c67_38 t_Table2_c67_45

private theorem ok_Table2_c67_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490454181419414592c60512cb08 10 t_Table2_c67_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11040490454181419400082020102cb08)
    (m2 := 0x11040490450081009400082020102ca08)
    (m3 := 0x11040080050081009400082020102ca08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_38 ok_Table2_c67_45

private def t_Table2_c67_47 : NatCert :=
  .branch 86 t_Table2_c67_37 t_Table2_c67_46

private theorem ok_Table2_c67_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040490454581419414592c60512cb08 10 t_Table2_c67_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11040480040080009414592c60512cb08)
    (m2 := 0x1040480040080008404182c20512cb08)
    (m3 := 0x1040480040080008404182c201028a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_37 ok_Table2_c67_46

private def t_Table2_c67_48 : NatCert :=
  (.leaf [0x6b41655f043b2f29036e6840035c3214037d436d7f04080902804c7603, 0x62014701])

private theorem ok_Table2_c67_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1a04069249000108b0804820000100300 9 t_Table2_c67_48 = true := by
  decide

private def t_Table2_c67_49 : NatCert :=
  (.leaf [0x6e6202050b0f0309270303231f4765045c68224004320814034c807603, 0x2901])

private theorem ok_Table2_c67_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100404124100010810004028c80108b28 9 t_Table2_c67_49 = true := by
  decide

private def t_Table2_c67_50 : NatCert :=
  (.leaf [0x0973027f2779035c68224004320814030f031f4904113b1703804c7603, 0x6e6202])

private theorem ok_Table2_c67_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x182484104100012010804008480928308 9 t_Table2_c67_50 = true := by
  decide

private def t_Table2_c67_51 : NatCert :=
  (.leaf [0x5c68402204270b025f0141050232140803171181034f797303804c7603, 0x6e6202])

private theorem ok_Table2_c67_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x302484104900090030004008400920920 9 t_Table2_c67_51 = true := by
  decide

private def t_Table2_c67_52 : NatCert :=
  (.leaf [0x6e6202096d7303040f7f43035c6822400432081403804c76030b112f03, 0x277902])

private theorem ok_Table2_c67_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x182486104100010090004808400128b08 9 t_Table2_c67_52 = true := by
  decide

private def t_Table2_c67_53 : NatCert :=
  (.leaf [
    0x6d4903670405110b2f040f73797f045c6822400408321403804c7603,
    0x6e620227434f09043b298147042341175f04])

private theorem ok_Table2_c67_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824861849000928b0804828c00928b28 10 t_Table2_c67_53 = true := by
  decide

private def t_Table2_c67_54 : NatCert :=
  .branch 101 t_Table2_c67_52 t_Table2_c67_53

private theorem ok_Table2_c67_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824861a49000928b0804828c00928b28 10 t_Table2_c67_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3824861041000928b0804828c00928b28)
    (m2 := 0x182486104100010090004828c00928b28)
    (m3 := 0x182486104100010090004808400128b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_52 ok_Table2_c67_53

private def t_Table2_c67_55 : NatCert :=
  .branch 31 t_Table2_c67_51 t_Table2_c67_54

private theorem ok_Table2_c67_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824861a49000928b0804828c80928b28 10 t_Table2_c67_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3824861a49000928b0804008400920b28)
    (m2 := 0x3824861a4900090030004008400920920)
    (m3 := 0x382484104900090030004008400920920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_51 ok_Table2_c67_54

private def t_Table2_c67_56 : NatCert :=
  .branch 107 t_Table2_c67_50 t_Table2_c67_55

private theorem ok_Table2_c67_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824869a49000928b0804828c80928b28 10 t_Table2_c67_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3824841041000928b0804828c80928b28)
    (m2 := 0x182484104100012010804828c80928b28)
    (m3 := 0x182484104100012010804008480928b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_50 ok_Table2_c67_55

private def t_Table2_c67_57 : NatCert :=
  .branch 125 t_Table2_c67_49 t_Table2_c67_56

private theorem ok_Table2_c67_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3a24869a49000928b0804828c80928b28 10 t_Table2_c67_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004041a49000928b0804828c80928b28)
    (m2 := 0x1004041241000108b0804828c80928b28)
    (m3 := 0x100404124100010810004028c80928b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_49 ok_Table2_c67_56

private def t_Table2_c67_58 : NatCert :=
  .branch 33 t_Table2_c67_48 t_Table2_c67_57

private theorem ok_Table2_c67_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3a24869a49000928b0804828e80928b28 10 t_Table2_c67_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3a24869a49000928b0804820000100b28)
    (m2 := 0x3a24869a49000108b0804820000100300)
    (m3 := 0x3a04069249000108b0804820000100300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_48 ok_Table2_c67_57

private def t_Table2_c67_59 : NatCert :=
  (.leaf [0x2301225e4003050b0f03210327031f294765045c3e6238044c807603])

private theorem ok_Table2_c67_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100400024500010814100028e80008828 9 t_Table2_c67_59 = true := by
  decide

private def t_Table2_c67_60 : NatCert :=
  (.leaf [
    0x81112f3b04490f6703046d7f73790422404c5e045c623e3804807c7603,
    0x29531f650405234741046b435f4f041721270b04])

private theorem ok_Table2_c67_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924828a4d008928b4900828e80828828 10 t_Table2_c67_60 = true := by
  decide

private def t_Table2_c67_61 : NatCert :=
  .branch 125 t_Table2_c67_59 t_Table2_c67_60

private theorem ok_Table2_c67_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3b24828a4d008928b4900828e80828828 10 t_Table2_c67_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004000a4d008928b4900828e80828828)
    (m2 := 0x1004000245000108b4900828e80828828)
    (m3 := 0x100400024500010814100028e80828828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_59 ok_Table2_c67_60

private def t_Table2_c67_62 : NatCert :=
  (.leaf [0x1a682603384a2c0e046244806e0436405e18044c3076030b010f090303, 0x5c5602325a143e04])

private theorem ok_Table2_c67_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10040410454401411414510400510ca08 9 t_Table2_c67_62 = true := by
  decide

private def t_Table2_c67_63 : NatCert :=
  (.leaf [
    0x6244806e0440365e1804050b210f04270309034c3076031f29476504,
    0x5c563203265a4a033e2c226804381a140e04])

private theorem ok_Table2_c67_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10040412454401491414512c68510ca28 10 t_Table2_c67_63 = true := by
  decide

private def t_Table2_c67_64 : NatCert :=
  .branch 35 t_Table2_c67_62 t_Table2_c67_63

private theorem ok_Table2_c67_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10040412454401491414512ce8510ca28 10 t_Table2_c67_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10040412454401491414510400510ca28)
    (m2 := 0x10040412454401411414510400510ca08)
    (m3 := 0x10040410454401411414510400510ca08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_62 ok_Table2_c67_63

private def t_Table2_c67_65 : NatCert :=
  (.leaf [0x26270214806203381a2c0e045f01111781030b6b05034f7973035a7602, 0x3201])

private theorem ok_Table2_c67_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30248080484008000010410c004924820 9 t_Table2_c67_65 = true := by
  decide

private def t_Table2_c67_66 : NatCert :=
  (.leaf [
    0x17112321040f4903670481292f3b046d73797f04380e322c0426141a6204,
    0x5f536503056b0b4704274f430904])

private theorem ok_Table2_c67_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2820828a480088288090492ca0492ca28 9 t_Table2_c67_66 = true := by
  decide

private def t_Table2_c67_67 : NatCert :=
  (.leaf [
    0x4921036704736d797f04292f813b04380e0214801a620426322c5a04,
    0x11172703435f4f530465476b2304050b0f0904])

private theorem ok_Table2_c67_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3820828a484088288090492ca0492ca28 10 t_Table2_c67_67 = true := by
  decide

private def t_Table2_c67_68 : NatCert :=
  .branch 118 t_Table2_c67_66 t_Table2_c67_67

private theorem ok_Table2_c67_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824828a484088288090492ca0492ca28 10 t_Table2_c67_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2820828a484088288090492ca0492ca28)
    (m2 := 0x2820828a480088288090492ca0492ca28)
    (m3 := 0x2820828a480088288090492ca0492ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_66 ok_Table2_c67_67

private def t_Table2_c67_69 : NatCert :=
  .branch 31 t_Table2_c67_65 t_Table2_c67_68

private theorem ok_Table2_c67_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3824828a484088288090492ca8492ca28 10 t_Table2_c67_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3824828a484088288090410c004924a28)
    (m2 := 0x3824828a484008000010410c004924820)
    (m3 := 0x38248080484008000010410c004924820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_65 ok_Table2_c67_68

private def t_Table2_c67_70 : NatCert :=
  (.leaf [0x6b47024165535f042f293b032c010901307602436d7f03367c1803264402])

private theorem ok_Table2_c67_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x904028208008009a0841924001000200 9 t_Table2_c67_70 = true := by
  decide

private def t_Table2_c67_71 : NatCert :=
  (.leaf [0x230129653b03052f110b0417180230362c26048103027c7602737902])

private theorem ok_Table2_c67_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212480020000000000841924801820828 9 t_Table2_c67_71 = true := by
  decide

private def t_Table2_c67_72 : NatCert :=
  (.leaf [0x2701090f0303736d797f040b112f03302c023618027c7602264402])

private theorem ok_Table2_c67_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9248200000000010004190c001028a08 9 t_Table2_c67_72 = true := by
  decide

private def t_Table2_c67_73 : NatCert :=
  (.leaf [0x494f026d73797f04302c023b81025f4123033618027c7602264402, 0x1f036703])

private theorem ok_Table2_c67_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482080800082120841104881000008 9 t_Table2_c67_73 = true := by
  decide

private def t_Table2_c67_74 : NatCert :=
  (.leaf [
    0x2f11813b041f49036704730f797f0417180236302c037c7602264402,
    0x29470553045f416b2304276d094f04])

private theorem ok_Table2_c67_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29248288080088292084192c881828228 10 t_Table2_c67_74 = true := by
  decide

private def t_Table2_c67_75 : NatCert :=
  .branch 11 t_Table2_c67_73 t_Table2_c67_74

private theorem ok_Table2_c67_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29248288080088292084192c881828a28 10 t_Table2_c67_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29248288080088292084192c881000008)
    (m2 := 0x292482880800882920841104881000008)
    (m3 := 0x292482880800082120841104881000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_73 ok_Table2_c67_74

private def t_Table2_c67_76 : NatCert :=
  .branch 101 t_Table2_c67_72 t_Table2_c67_75

private theorem ok_Table2_c67_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2924828a080088292084192c881828a28 10 t_Table2_c67_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29248200000008292084192c881828a28)
    (m2 := 0x9248200000000010004192c881828a28)
    (m3 := 0x9248200000000010004190c001028a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_72 ok_Table2_c67_75

private def t_Table2_c67_77 : NatCert :=
  .branch 67 t_Table2_c67_71 t_Table2_c67_76

private theorem ok_Table2_c67_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2924828a08008829a084192c881828a28 10 t_Table2_c67_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2924828a080000000084192c881828a28)
    (m2 := 0x292480020000000000841924801820a28)
    (m3 := 0x212480020000000000841924801820828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_71 ok_Table2_c67_76

private def t_Table2_c67_78 : NatCert :=
  .branch 33 t_Table2_c67_70 t_Table2_c67_77

private theorem ok_Table2_c67_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2924828a08008829a084192ca81828a28 10 t_Table2_c67_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2924828a08008829a0841924001000a28)
    (m2 := 0x2924828a08008009a0841924001000200)
    (m3 := 0x2904028208008009a0841924001000200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_70 ok_Table2_c67_77

private def t_Table2_c67_79 : NatCert :=
  (.leaf [0x2179020f09730304276d7f43045e224c036e4a025a32020b112f03767c02])

private theorem ok_Table2_c67_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92486000440014080004808600028a08 9 t_Table2_c67_79 = true := by
  decide

private def t_Table2_c67_80 : NatCert :=
  (.leaf [
    0x5e18224c040979020f217303046d277f430480767c030b112f03,
    0x4a44685604265a30360462383e1404322c0e6e04])

private theorem ok_Table2_c67_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19248610444401418414590c60112ca08 10 t_Table2_c67_80 = true := by
  decide

private def t_Table2_c67_81 : NatCert :=
  .branch 26 t_Table2_c67_79 t_Table2_c67_80

private theorem ok_Table2_c67_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19248610444401418414590c60512ca08 10 t_Table2_c67_81 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x192486104444014184145808600028a08)
    (m2 := 0x192486104444014080004808600028a08)
    (m3 := 0x192486000440014080004808600028a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_79 ok_Table2_c67_80

private def t_Table2_c67_82 : NatCert :=
  (.leaf [0x5f014c185e030b01171181036b0541037c76024f797303560e02803e02])

private theorem ok_Table2_c67_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312480800c04090024000000001824820 9 t_Table2_c67_82 = true := by
  decide

private def t_Table2_c67_83 : NatCert :=
  (.leaf [0x7f0143494f5f046d736779044c185e037c7602813b02560e02803e02])

private theorem ok_Table2_c67_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482080c04092084800000001004000 9 t_Table2_c67_83 = true := by
  decide

private def t_Table2_c67_84 : NatCert :=
  (.leaf [0x43494f03736d6779045e184c035f4123030e56020f090b037c76023e01])

private theorem ok_Table2_c67_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12482080c040920a400000080100ca00 9 t_Table2_c67_84 = true := by
  decide

private def t_Table2_c67_85 : NatCert :=
  (.leaf [
    0x436d4f0904175f413b0473790f7f044c185e03560e027c7602803e02,
    0x2f110b5304214903670447296b2304])

private theorem ok_Table2_c67_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x192482880c048928a4800820a0182ca08 10 t_Table2_c67_85 = true := by
  decide

private def t_Table2_c67_86 : NatCert :=
  .branch 129 t_Table2_c67_84 t_Table2_c67_85

private theorem ok_Table2_c67_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482880c048928a4800820a0182ca08 10 t_Table2_c67_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x12482880c048928a4800820a0182ca08)
    (m2 := 0x12482080c040928a4800820a0182ca08)
    (m3 := 0x12482080c040920a4000000a0182ca08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_84 ok_Table2_c67_85

private def t_Table2_c67_87 : NatCert :=
  .branch 5 t_Table2_c67_83 t_Table2_c67_86

private theorem ok_Table2_c67_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482880c048928a4800820a0182ca28 10 t_Table2_c67_87 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392482880c048928a4800820a01004000)
    (m2 := 0x392482880c048928a4800000001004000)
    (m3 := 0x392482880c04092084800000001004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_83 ok_Table2_c67_86

private def t_Table2_c67_88 : NatCert :=
  .branch 31 t_Table2_c67_82 t_Table2_c67_87

private theorem ok_Table2_c67_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482880c048928a4800820a8182ca28 10 t_Table2_c67_88 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392482880c048928a4800000001824a28)
    (m2 := 0x392482880c04090024000000001824820)
    (m3 := 0x392480800c04090024000000001824820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_82 ok_Table2_c67_87

private def t_Table2_c67_89 : NatCert :=
  (.leaf [0x6b2f025e4c02413b5f03472953037c760230362c03180e140309016d7f02])

private theorem ok_Table2_c67_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90402800c00810820841920001104200 9 t_Table2_c67_89 = true := by
  decide

private def t_Table2_c67_90 : NatCert :=
  (.leaf [0x365e4c3004270b026b0541032c2202180e1403171181037c76024f797303, 0x5f01])

private theorem ok_Table2_c67_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212480800c00090020041108401924820 9 t_Table2_c67_90 = true := by
  decide

private def t_Table2_c67_91 : NatCert :=
  (.leaf [0x5e364c30042c22027367024f495f036d797f27047c7602180e14033b8102])

private theorem ok_Table2_c67_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482080c00092000841108401104000 9 t_Table2_c67_91 = true := by
  decide

private def t_Table2_c67_92 : NatCert :=
  (.leaf [0x365e4c30040f73496704222c02180e140309270b037c76025f234103, 0x6d4f7903])

private theorem ok_Table2_c67_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12482080c00092020041108c0110ca00 9 t_Table2_c67_92 = true := by
  decide

private def t_Table2_c67_93 : NatCert :=
  (.leaf [
    0x6d49670304175f413b045e30364c040f73797f04222c02180e14037c7602,
    0x6b47232904530b2f1104274f0903])

private theorem ok_Table2_c67_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92482880c00892820841928c0192ca08 10 t_Table2_c67_93 = true := by
  decide

private def t_Table2_c67_94 : NatCert :=
  .branch 129 t_Table2_c67_92 t_Table2_c67_93

private theorem ok_Table2_c67_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482880c00892820841928c0192ca08 10 t_Table2_c67_94 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x12482880c00892820841928c0192ca08)
    (m2 := 0x12482080c00092820841928c0192ca08)
    (m3 := 0x12482080c00092020041108c0192ca08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_92 ok_Table2_c67_93

private def t_Table2_c67_95 : NatCert :=
  .branch 5 t_Table2_c67_91 t_Table2_c67_94

private theorem ok_Table2_c67_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482880c00892820841928c0192ca28 10 t_Table2_c67_95 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292482880c00892820841928c01104000)
    (m2 := 0x292482880c00892820841108401104000)
    (m3 := 0x292482880c00092000841108401104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_91 ok_Table2_c67_94

private def t_Table2_c67_96 : NatCert :=
  .branch 31 t_Table2_c67_90 t_Table2_c67_95

private theorem ok_Table2_c67_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482880c00892820841928c8192ca28 10 t_Table2_c67_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292482880c00892820841108401924a28)
    (m2 := 0x292482880c00090020041108401924820)
    (m3 := 0x292480800c00090020041108401924820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_90 ok_Table2_c67_95

private def t_Table2_c67_97 : NatCert :=
  .branch 33 t_Table2_c67_89 t_Table2_c67_96

private theorem ok_Table2_c67_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482880c00892820841928e8192ca28 10 t_Table2_c67_97 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292482880c00892820841920001104a28)
    (m2 := 0x292482880c00810820841920001104200)
    (m3 := 0x290402800c00810820841920001104200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_89 ok_Table2_c67_96

private def t_Table2_c67_98 : NatCert :=
  (.leaf [
    0x535f434f04491f0367045e4c62034729813b046d73797f0480767c03,
    0x21271711041418026b2f412304050f090b04])

private theorem ok_Table2_c67_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392482884c008928a0800828a81928a28 10 t_Table2_c67_98 = true := by
  decide

private def t_Table2_c67_99 : NatCert :=
  (.leaf [0x430149671f03046d4f7379044a68022223025e5a300318360e035f413b03])

private theorem ok_Table2_c67_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2082180c400860a0841000c81004008 9 t_Table2_c67_99 = true := by
  decide

private def t_Table2_c67_100 : NatCert :=
  (.leaf [0x381a623e0432145a30041f7f43034a0e6e036d734f79045f4123033b8102, 0x49670303684c225604])

private theorem ok_Table2_c67_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2820861848440960a4905000c84104008 9 t_Table2_c67_100 = true := by
  decide

private def t_Table2_c67_101 : NatCert :=
  (.leaf [
    0x5e68626e04437f0249671f03046d734f79045f4123033b8102325a561404,
    0x30764c0338224a3e041a0e361804])

private theorem ok_Table2_c67_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x282486184c440960a4945000c85104008 10 t_Table2_c67_101 = true := by
  decide

private def t_Table2_c67_102 : NatCert :=
  .branch 124 t_Table2_c67_100 t_Table2_c67_101

private theorem ok_Table2_c67_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486184c440960a4945000c85104008 10 t_Table2_c67_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x282086184c440960a4945000c85104008)
    (m2 := 0x2820861848440960a4945000c85104008)
    (m3 := 0x2820861848440960a4905000c85104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_100 ok_Table2_c67_101

private def t_Table2_c67_103 : NatCert :=
  .branch 128 t_Table2_c67_99 t_Table2_c67_102

private theorem ok_Table2_c67_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486184c440960a4945000c85104008 10 t_Table2_c67_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2082184c440960a4945000c85104008)
    (m2 := 0x2082180c400860a4945000c85104008)
    (m3 := 0x2082180c400860a0841000c85104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_99 ok_Table2_c67_102

private def t_Table2_c67_104 : NatCert :=
  (.leaf [0x621a683e045e367c1804320e6e03171123032f293b035a3076037901, 0x4a224c038014385604])

private theorem ok_Table2_c67_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112404104444014004945820c05924000 9 t_Table2_c67_104 = true := by
  decide

private def t_Table2_c67_105 : NatCert :=
  (.leaf [
    0x365e5a30040e4a6e031711230504812f293b04807c760321797303,
    0x56143832044c2218031a3e626804])

private theorem ok_Table2_c67_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312484104444014004945820e05924020 10 t_Table2_c67_105 = true := by
  decide

private def t_Table2_c67_106 : NatCert :=
  .branch 3 t_Table2_c67_104 t_Table2_c67_105

private theorem ok_Table2_c67_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312484104444014004945820e05924028 10 t_Table2_c67_106 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x312484104444014004945820e05924000)
    (m2 := 0x312484104444014004945820c05924000)
    (m3 := 0x312484104444014004945820c05924000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_104 ok_Table2_c67_105

private def t_Table2_c67_107 : NatCert :=
  (.leaf [
    0x2317115f046d0973790441473b03180e02224a68035e365a3004,
    0x534f021f490f670421270303056b292f04])

private theorem ok_Table2_c67_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2082980c40886820841828e8182c228 10 t_Table2_c67_107 = true := by
  decide

private def t_Table2_c67_108 : NatCert :=
  (.leaf [
    0x6b47022f30026d4f0903325a143e04730f797f045e68626e04767c02,
    0x1a380e36044a224c56041f49036704])

private theorem ok_Table2_c67_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9248698444409680414580048410c208 10 t_Table2_c67_108 = true := by
  decide

private def t_Table2_c67_109 : NatCert :=
  (.leaf [0x7f73021f6702495f026d794f2704367c18035e6e023b81023076023e01])

private theorem ok_Table2_c67_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486080c00082004841008081000000 9 t_Table2_c67_109 = true := by
  decide

private def t_Table2_c67_110 : NatCert :=
  (.leaf [0x7301671f026d797f2704381a02494f5f030e6e0214323e5a043b81027c01])

private theorem ok_Table2_c67_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292086080840082004904008084104000 9 t_Table2_c67_110 = true := by
  decide

private def t_Table2_c67_111 : NatCert :=
  (.leaf [
    0x3e384a22045e68626e047f7302671f02495f026d4f7927047c76023b8102,
    0x361a180e045a14323004])

private theorem ok_Table2_c67_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486184c40086004945008485104000 10 t_Table2_c67_111 = true := by
  decide

private def t_Table2_c67_112 : NatCert :=
  .branch 76 t_Table2_c67_110 t_Table2_c67_111

private theorem ok_Table2_c67_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486184c40096004945008485104000 10 t_Table2_c67_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486184840082004945008485104000)
    (m2 := 0x292086080840082004904008084104000)
    (m3 := 0x292086080840082004904008084104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_110 ok_Table2_c67_111

private def t_Table2_c67_113 : NatCert :=
  .branch 86 t_Table2_c67_109 t_Table2_c67_112

private theorem ok_Table2_c67_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486184c44096004945008485104000 10 t_Table2_c67_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486080c00082004945008485104000)
    (m2 := 0x292486080c00082004841008085104000)
    (m3 := 0x292486080c00082004841008081000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_109 ok_Table2_c67_112

private def t_Table2_c67_114 : NatCert :=
  (.leaf [0x68621a3e044c7630038111024f7379035f6b41034a0e6e035e36187c04, 0x382202270132145a5604])

private theorem ok_Table2_c67_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212484904c44094024145008405124000 10 t_Table2_c67_114 = true := by
  decide

private def t_Table2_c67_115 : NatCert :=
  (.leaf [
    0x490367033b812f29046d274f09046b474103626e02730f797f047c7602,
    0x1a0e36035a301403535f1103])

private theorem ok_Table2_c67_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29248688484088282084182800412c208 10 t_Table2_c67_115 = true := by
  decide

private def t_Table2_c67_116 : NatCert :=
  (.leaf [
    0x363032033b812f29046d274f09046b23474104730f797f04767c02,
    0x141a1803210367035e6202535f1103])

private theorem ok_Table2_c67_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292482884c00880820845828a05128208 10 t_Table2_c67_116 = true := by
  decide

private def t_Table2_c67_117 : NatCert :=
  (.leaf [
    0x141a383e046d274f09046b23474104320e6e0379730f7f04365e187c04,
    0x76305a032149036704535f11036256684c043b812f2904])

private theorem ok_Table2_c67_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44892824945828a0512c208 11 t_Table2_c67_117 = true := by
  decide

private def t_Table2_c67_118 : NatCert :=
  .branch 74 t_Table2_c67_116 t_Table2_c67_117

private theorem ok_Table2_c67_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44896824945828a0512c208 11 t_Table2_c67_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486984c00880820845828a0512c208)
    (m2 := 0x292482884c00880820845828a0512c208)
    (m3 := 0x292482884c00880820845828a05128208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_116 ok_Table2_c67_117

private def t_Table2_c67_119 : NatCert :=
  .branch 34 t_Table2_c67_115 t_Table2_c67_118

private theorem ok_Table2_c67_119 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44896824945828e0512c208 11 t_Table2_c67_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486984c4489682494182800412c208)
    (m2 := 0x292486984c4088282084182800412c208)
    (m3 := 0x29248688484088282084182800412c208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_115 ok_Table2_c67_118

private def t_Table2_c67_120 : NatCert :=
  .branch 31 t_Table2_c67_114 t_Table2_c67_119

private theorem ok_Table2_c67_120 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44896824945828e8512c208 11 t_Table2_c67_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486984c44896824945008405124208)
    (m2 := 0x292486984c44094024145008405124000)
    (m3 := 0x292484904c44094024145008405124000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_114 ok_Table2_c67_119

private def t_Table2_c67_121 : NatCert :=
  .branch 5 t_Table2_c67_113 t_Table2_c67_120

private theorem ok_Table2_c67_121 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44896824945828e8512c228 11 t_Table2_c67_121 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486984c44896824945828e85104000)
    (m2 := 0x292486984c44896824945008485104000)
    (m3 := 0x292486984c44096004945008485104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_113 ok_Table2_c67_120

private def t_Table2_c67_122 : NatCert :=
  .branch 23 t_Table2_c67_108 t_Table2_c67_121

private theorem ok_Table2_c67_122 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292486984c44896824945828e8592c228 11 t_Table2_c67_122 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292486984c4489682494580048410c208)
    (m2 := 0x292486984c4489680414580048410c208)
    (m3 := 0x29248698444409680414580048410c208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_108 ok_Table2_c67_121

private def t_Table2_c67_123 : NatCert :=
  .branch 128 t_Table2_c67_107 t_Table2_c67_122

private theorem ok_Table2_c67_123 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c44896824945828e8592c228 11 t_Table2_c67_123 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2082984c44896824945828e8592c228)
    (m2 := 0x2082980c40886824945828e8592c228)
    (m3 := 0x2082980c40886820841828e8592c228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_107 ok_Table2_c67_122

private def t_Table2_c67_124 : NatCert :=
  .branch 67 t_Table2_c67_106 t_Table2_c67_123

private theorem ok_Table2_c67_124 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c448968a4945828e8592c228 11 t_Table2_c67_124 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392486984c44014004945828e8592c228)
    (m2 := 0x392484104444014004945820e05924228)
    (m3 := 0x312484104444014004945820e05924028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_106 ok_Table2_c67_123

private def t_Table2_c67_125 : NatCert :=
  .branch 11 t_Table2_c67_103 t_Table2_c67_124

private theorem ok_Table2_c67_125 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c448968a4945828e8592ca28 11 t_Table2_c67_125 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392486984c448968a4945828e85104008)
    (m2 := 0x392486984c448968a4945000c85104008)
    (m3 := 0x392486984c440960a4945000c85104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_103 ok_Table2_c67_124

private def t_Table2_c67_126 : NatCert :=
  .branch 44 t_Table2_c67_98 t_Table2_c67_125

private theorem ok_Table2_c67_126 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c448968a4945928e8592ca28 11 t_Table2_c67_126 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392486984c448968a0800828a8192ca28)
    (m2 := 0x392486984c008928a0800828a81928a28)
    (m3 := 0x392482884c008928a0800828a81928a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_98 ok_Table2_c67_125

private def t_Table2_c67_127 : NatCert :=
  .branch 68 t_Table2_c67_97 t_Table2_c67_126

private theorem ok_Table2_c67_127 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c448969a4945928e8592ca28 11 t_Table2_c67_127 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392486984c40892820841928e8592ca28)
    (m2 := 0x392482880c00892820841928e8192ca28)
    (m3 := 0x292482880c00892820841928e8192ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_97 ok_Table2_c67_126

private def t_Table2_c67_128 : NatCert :=
  .branch 38 t_Table2_c67_88 t_Table2_c67_127

private theorem ok_Table2_c67_128 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x392486984c448969a494592ce8592ca28 11 t_Table2_c67_128 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x392486984c448969a4800820a8182ca28)
    (m2 := 0x392486984c048928a4800820a8182ca28)
    (m3 := 0x392482880c048928a4800820a8182ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_88 ok_Table2_c67_127

private def t_Table2_c67_129 : NatCert :=
  .branch 101 t_Table2_c67_81 t_Table2_c67_128

private theorem ok_Table2_c67_129 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924869a4c448969a494592ce8592ca28 11 t_Table2_c67_129 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3924861044440969a494592ce8592ca28)
    (m2 := 0x19248610444401418414592ce8592ca28)
    (m3 := 0x19248610444401418414590c60512ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_81 ok_Table2_c67_128

private def t_Table2_c67_130 : NatCert :=
  .branch 92 t_Table2_c67_78 t_Table2_c67_129

private theorem ok_Table2_c67_130 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924869a4d448969a494592ce8592ca28 11 t_Table2_c67_130 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3924828a08008829a494592ce8592ca28)
    (m2 := 0x2924828a08008829a084192ce8592ca28)
    (m3 := 0x2924828a08008829a084192ca81828a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_78 ok_Table2_c67_129

private def t_Table2_c67_131 : NatCert :=
  .branch 64 t_Table2_c67_69 t_Table2_c67_130

private theorem ok_Table2_c67_131 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3924869a4d448969b494592ce8592ca28 11 t_Table2_c67_131 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3924869a4d4488288090492ce8592ca28)
    (m2 := 0x3924828a484088288090492ca8492ca28)
    (m3 := 0x3824828a484088288090492ca8492ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_69 ok_Table2_c67_130

private def t_Table2_c67_132 : NatCert :=
  .branch 125 t_Table2_c67_64 t_Table2_c67_131

private theorem ok_Table2_c67_132 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3b24869a4d448969b494592ce8592ca28 11 t_Table2_c67_132 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004041a4d448969b494592ce8592ca28)
    (m2 := 0x1004041245440149b494592ce8592ca28)
    (m3 := 0x10040412454401491414512ce8592ca28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_64 ok_Table2_c67_131

private def t_Table2_c67_133 : NatCert :=
  .branch 8 t_Table2_c67_61 t_Table2_c67_132

private theorem ok_Table2_c67_133 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3b24869a4d448969b494592ce8592cb28 11 t_Table2_c67_133 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3b24869a4d448969b494592ce80828828)
    (m2 := 0x3b24869a4d448969b4900828e80828828)
    (m3 := 0x3b24869a4d008928b4900828e80828828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_61 ok_Table2_c67_132

private def t_Table2_c67_134 : NatCert :=
  .branch 84 t_Table2_c67_58 t_Table2_c67_133

private theorem ok_Table2_c67_134 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3b24869a4d458969b494592ce8592cb28 11 t_Table2_c67_134 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3b24869a49000928b494592ce8592cb28)
    (m2 := 0x3a24869a49000928b0804828e8592cb28)
    (m3 := 0x3a24869a49000928b0804828e80928b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_58 ok_Table2_c67_133

private def t_Table2_c67_135 : NatCert :=
  .branch 131 t_Table2_c67_47 t_Table2_c67_134

private theorem ok_Table2_c67_135 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb24869a4d458969b494592ce8592cb28 11 t_Table2_c67_135 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1104069a4d458969b494592ce8592cb28)
    (m2 := 0x1104049045458169b494592ce8592cb28)
    (m3 := 0x11040490454581419414592ce8592cb28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_47 ok_Table2_c67_134

private def t_Table2_c67_136 : NatCert :=
  .branch 116 t_Table2_c67_36 t_Table2_c67_135

private theorem ok_Table2_c67_136 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869a4d458969b494592ce8592cb28 11 t_Table2_c67_136 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xab20028a0d458969b494592ce8592cb28)
    (m2 := 0xab20028a09418829a494592ce8592cb28)
    (m3 := 0xab20028a09418829a4841828a8592cb28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_36 ok_Table2_c67_135

private def t_Table2_c67_137 : NatCert :=
  .branch 80 t_Table2_c67_25 t_Table2_c67_136

private theorem ok_Table2_c67_137 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869a4d459969b494592ce8592cb28 11 t_Table2_c67_137 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb25869a0c008028a094592ce8592cb28)
    (m2 := 0xbb24829a0c008028a0941828a8592cb28)
    (m3 := 0xbb24829a0c008028a0941828a85828a28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_25 ok_Table2_c67_136

private def t_Table2_c67_138 : NatCert :=
  .branch 7 t_Table2_c67_12 t_Table2_c67_137

private theorem ok_Table2_c67_138 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869a4d459969b494592ce8592cba8 11 t_Table2_c67_138 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xbb25869a4d459969b494592ce8510c000)
    (m2 := 0xbb25869a4d459969b414512c68510c000)
    (m3 := 0xbb25869a454591491414512c68510c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c67_12 ok_Table2_c67_137

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_67`. -/
theorem Table2_132_chunk_67 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869a4d459969b494592ce8592cba8 11 c = true :=
  ⟨t_Table2_c67_138, ok_Table2_c67_138⟩

end ForbiddenDifferences
