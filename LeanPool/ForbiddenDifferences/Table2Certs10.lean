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
# Branch-and-Bound Certificates for Table2 (Part 10)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c31_0 : NatCert :=
  (.leaf [0x185e02785c6214044044027c8076031d6502173502210f02])

private theorem ok_Table2_c31_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x111400024500000110020000221908000 8 t_Table2_c31_0 = true := by
  decide

private def t_Table2_c31_1 : NatCert :=
  (.leaf [0x7814180315275b035c625e034044021d65027c80760317333503])

private theorem ok_Table2_c31_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x111400024580000110028008021b00000 8 t_Table2_c31_1 = true := by
  decide

private def t_Table2_c31_2 : NatCert :=
  (.leaf [0x145c7862045e1840037c8076037d8302650d02670f1503])

private theorem ok_Table2_c31_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9314000a450000001000000000130a000 8 t_Table2_c31_2 = true := by
  decide

private def t_Table2_c31_3 : NatCert :=
  (.leaf [0x5e1802171d1b03625c1403616502404402393502807c76030301])

private theorem ok_Table2_c31_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110400026500000110220000029900008 8 t_Table2_c31_3 = true := by
  decide

private def t_Table2_c31_4 : NatCert :=
  (.leaf [0x625c5e03781418037d01404402807c76038365020d03027f1b02])

private theorem ok_Table2_c31_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1400024500000110000000009102008 8 t_Table2_c31_4 = true := by
  decide

private def t_Table2_c31_5 : NatCert :=
  (.leaf [0x145c021b3f2103152703090440185e03786244037c807603357d02, 0x0f397f03])

private theorem ok_Table2_c31_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1b1400004500000118220008209308208 8 t_Table2_c31_5 = true := by
  decide

private def t_Table2_c31_6 : NatCert :=
  (.leaf [
    0x27216f1d045b03090d04177d358304785c621404185e02404402807c7603,
    0x0f1b7f61041567393f04])

private theorem ok_Table2_c31_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1408086580000118220008229b0a208 9 t_Table2_c31_6 = true := by
  decide

private def t_Table2_c31_7 : NatCert :=
  .branch 101 t_Table2_c31_5 t_Table2_c31_6

private theorem ok_Table2_c31_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b14080a6580000118220008229b0a208 9 t_Table2_c31_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b1400004500000118220008229b0a208)
    (m2 := 0x1b1400004500000118220008229b0a208)
    (m3 := 0x1b1400004500000118220008209308208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_5 ok_Table2_c31_6

private def t_Table2_c31_8 : NatCert :=
  .branch 51 t_Table2_c31_4 t_Table2_c31_7

private theorem ok_Table2_c31_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b14080a6580000118228008229b0a208 9 t_Table2_c31_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b14080a6580000110000000029b0a208)
    (m2 := 0x9b1408024500000110000000009102008)
    (m3 := 0x9b1400024500000110000000009102008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_4 ok_Table2_c31_7

private def t_Table2_c31_9 : NatCert :=
  .branch 121 t_Table2_c31_3 t_Table2_c31_8

private theorem ok_Table2_c31_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b34080a6580000118228008229b0a208 9 t_Table2_c31_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110400026580000118228008229b0a208)
    (m2 := 0x110400026500000118228008229b0a208)
    (m3 := 0x110400026500000110220000029b0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_3 ok_Table2_c31_8

private def t_Table2_c31_10 : NatCert :=
  .branch 69 t_Table2_c31_2 t_Table2_c31_9

private theorem ok_Table2_c31_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b34080a6580000318228008229b0a208 9 t_Table2_c31_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b34080a6580000010000008229b0a208)
    (m2 := 0x9b14000a450000001000000000130a208)
    (m3 := 0x9314000a450000001000000000130a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_2 ok_Table2_c31_9

private def t_Table2_c31_11 : NatCert :=
  .branch 115 t_Table2_c31_1 t_Table2_c31_10

private theorem ok_Table2_c31_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b34880a6580000318228008229b0a208 9 t_Table2_c31_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x111400024580000318228008229b0a208)
    (m2 := 0x111400024580000110228008229b0a208)
    (m3 := 0x111400024580000110028008021b0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_1 ok_Table2_c31_10

private def t_Table2_c31_12 : NatCert :=
  .branch 109 t_Table2_c31_0 t_Table2_c31_11

private theorem ok_Table2_c31_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b348a0a6580000318228008229b0a208 9 t_Table2_c31_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x911400024500000318228008229b0a208)
    (m2 := 0x111400024500000110028008229b0a208)
    (m3 := 0x11140002450000011002000022190a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_0 ok_Table2_c31_11

private def t_Table2_c31_13 : NatCert :=
  (.leaf [0x505a26032218405e047a321480041d6502212d0f03173502])

private theorem ok_Table2_c31_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104000020440100010024204621908000 8 t_Table2_c31_13 = true := by
  decide

private def t_Table2_c31_14 : NatCert :=
  (.leaf [0x40502203185a5e037d0167836503353f027a321480040d0f02])

private theorem ok_Table2_c31_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9240000a044010001802400040110a000 8 t_Table2_c31_14 = true := by
  decide

private def t_Table2_c31_15 : NatCert :=
  (.leaf [0x171d1b03505a26031822405e04616502393502321480032d0302])

private theorem ok_Table2_c31_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100000022440100010224204429900008 8 t_Table2_c31_15 = true := by
  decide

private def t_Table2_c31_16 : NatCert :=
  (.leaf [
    0x45035b09042b0d357d04171d836504505a26032218405e0414327a8004,
    0x332d6f0f042115673f041b61397f04])

private theorem ok_Table2_c31_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a40080a24c010021822c284629b0a208 9 t_Table2_c31_16 = true := by
  decide

private def t_Table2_c31_17 : NatCert :=
  .branch 121 t_Table2_c31_15 t_Table2_c31_16

private theorem ok_Table2_c31_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a60080a24c010021822c284629b0a208 9 t_Table2_c31_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1000000224c010021822c284629b0a208)
    (m2 := 0x10000002244010001822c284629b0a208)
    (m3 := 0x100000022440100010224204429b0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_15 ok_Table2_c31_16

private def t_Table2_c31_18 : NatCert :=
  .branch 39 t_Table2_c31_14 t_Table2_c31_17

private theorem ok_Table2_c31_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a60080a24c010021822c28c629b0a208 9 t_Table2_c31_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a60080a24c010021802400040110a208)
    (m2 := 0x9a60080a244010001802400040110a000)
    (m3 := 0x9240000a044010001802400040110a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_14 ok_Table2_c31_17

private def t_Table2_c31_19 : NatCert :=
  .branch 109 t_Table2_c31_13 t_Table2_c31_18

private theorem ok_Table2_c31_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a600a0a24c010021822c28c629b0a208 9 t_Table2_c31_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90400002044010021822c28c629b0a208)
    (m2 := 0x10400002044010001002c28c629b0a208)
    (m3 := 0x10400002044010001002420462190a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_13 ok_Table2_c31_18

private def t_Table2_c31_20 : NatCert :=
  (.leaf [0x561a800322405e03212d0f031d6502173502])

private theorem ok_Table2_c31_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100000020404000010020200624808000 8 t_Table2_c31_20 = true := by
  decide

private def t_Table2_c31_21 : NatCert :=
  (.leaf [0x56500274405e031808027a7c76031d65022d0f02173502])

private theorem ok_Table2_c31_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14500020404100010020200021808100 8 t_Table2_c31_21 = true := by
  decide

private def t_Table2_c31_22 : NatCert :=
  (.leaf [0x5e18023026027c7602212d0f03363502171d65033e01])

private theorem ok_Table2_c31_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10400020400000004061204221808000 8 t_Table2_c31_22 = true := by
  decide

private def t_Table2_c31_23 : NatCert :=
  (.leaf [0x5e01180e02405c3e037a7c807604212d0f031d6502173502])

private theorem ok_Table2_c31_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440002050000001402020022180c000 8 t_Table2_c31_23 = true := by
  decide

private def t_Table2_c31_24 : NatCert :=
  (.leaf [
    0x1a684462045a5e5430047a807c7604212d0f03363502171d6503,
    0x3e5c50320414080e18047440224a04])

private theorem ok_Table2_c31_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11450012454110411406520062590c100 9 t_Table2_c31_24 = true := by
  decide

private def t_Table2_c31_25 : NatCert :=
  .branch 38 t_Table2_c31_23 t_Table2_c31_24

private theorem ok_Table2_c31_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11450012454110411406520462590c100 9 t_Table2_c31_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11450012454110411402020022180c100)
    (m2 := 0x11450012450000001402020022180c000)
    (m3 := 0x11440002050000001402020022180c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_23 ok_Table2_c31_24

private def t_Table2_c31_26 : NatCert :=
  .branch 86 t_Table2_c31_22 t_Table2_c31_25

private theorem ok_Table2_c31_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11450012454510411406520462590c100 9 t_Table2_c31_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11450002040000001406520462590c100)
    (m2 := 0x1040002040000000406120422590c100)
    (m3 := 0x10400020400000004061204221808000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_22 ok_Table2_c31_25

private def t_Table2_c31_27 : NatCert :=
  .branch 32 t_Table2_c31_21 t_Table2_c31_26

private theorem ok_Table2_c31_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11450012454510411406520472590c100 9 t_Table2_c31_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114500124545104114060200021808100)
    (m2 := 0x114500124544100010020200021808100)
    (m3 := 0x114500020404100010020200021808100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_21 ok_Table2_c31_26

private def t_Table2_c31_28 : NatCert :=
  .branch 120 t_Table2_c31_20 t_Table2_c31_27

private theorem ok_Table2_c31_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11550012454510411406520472590c100 9 t_Table2_c31_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10000002454510411406520472590c100)
    (m2 := 0x10000002040400001406520472590c100)
    (m3 := 0x10000002040400001002020062590c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_20 ok_Table2_c31_27

private def t_Table2_c31_29 : NatCert :=
  (.leaf [
    0x45276f7f040f031509042b0d7d3504171d83650456801a0322405e03,
    0x73211b032d5b61033367393f04])

private theorem ok_Table2_c31_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a00880a248400021822828862ca0a208 9 t_Table2_c31_29 = true := by
  decide

private def t_Table2_c31_30 : NatCert :=
  (.leaf [0x275b150340185e031d650256500803173335037a7c7603])

private theorem ok_Table2_c31_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14400020484100010028008021a00100 8 t_Table2_c31_30 = true := by
  decide

private def t_Table2_c31_31 : NatCert :=
  (.leaf [0x5e0174405650047d0d021808027a7c7603836502354502791502])

private theorem ok_Table2_c31_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x836500020404100210020000001202100 8 t_Table2_c31_31 = true := by
  decide

private def t_Table2_c31_32 : NatCert :=
  (.leaf [
    0x15673f03042b7d0d3504171d836504405e180374565008047a7c7603,
    0x7927455b0433090f6f0439617f1b04])

private theorem ok_Table2_c31_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b65080a2484100218228088029a0a308 9 t_Table2_c31_32 = true := by
  decide

private def t_Table2_c31_33 : NatCert :=
  .branch 45 t_Table2_c31_31 t_Table2_c31_32

private theorem ok_Table2_c31_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b65080a2484100218228288029a0a308 9 t_Table2_c31_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b65080a2484100210020000001a0a308)
    (m2 := 0x8b65080a0404100210020000001202100)
    (m3 := 0x836500020404100210020000001202100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_31 ok_Table2_c31_32

private def t_Table2_c31_34 : NatCert :=
  .branch 115 t_Table2_c31_30 t_Table2_c31_33

private theorem ok_Table2_c31_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b65880a2484100218228288029a0a308 9 t_Table2_c31_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x14400020484100218228288029a0a308)
    (m2 := 0x14400020484100010228288029a0a308)
    (m3 := 0x14400020484100010028008021a0a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_30 ok_Table2_c31_33

private def t_Table2_c31_35 : NatCert :=
  (.leaf [0x180136543003260844032715023335027c7602171d6503])

private theorem ok_Table2_c31_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1040002000100010006900c021a00100 8 t_Table2_c31_35 = true := by
  decide

private def t_Table2_c31_36 : NatCert :=
  (.leaf [0x18015e300233275b15043635027c807603171d65031a6802])

private theorem ok_Table2_c31_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110400120480000000069008025a00000 8 t_Table2_c31_36 = true := by
  decide

private def t_Table2_c31_37 : NatCert :=
  (.leaf [0x5e1854031a620268404a03275b1503651d027c7602173502])

private theorem ok_Table2_c31_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10400124481004010020008025a00000 8 t_Table2_c31_37 = true := by
  decide

private def t_Table2_c31_38 : NatCert :=
  (.leaf [
    0x683e4462045e184022047a807c7604275b1503333502171d6503,
    0x1a0e14560454365a3004086e4a2604])

private theorem ok_Table2_c31_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144041244c500411406900c425b04100 9 t_Table2_c31_38 = true := by
  decide

private def t_Table2_c31_39 : NatCert :=
  .branch 50 t_Table2_c31_37 t_Table2_c31_38

private theorem ok_Table2_c31_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144041244c500411406d00c425b04100 9 t_Table2_c31_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1144041244c5004010020008025b04100)
    (m2 := 0x114404124481004010020008025a00000)
    (m3 := 0x10400124481004010020008025a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_37 ok_Table2_c31_38

private def t_Table2_c31_40 : NatCert :=
  .branch 80 t_Table2_c31_36 t_Table2_c31_39

private theorem ok_Table2_c31_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144041244c510411406d00c425b04100 9 t_Table2_c31_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11440412048000000006d00c425b04100)
    (m2 := 0x110400120480000000069008025b04100)
    (m3 := 0x110400120480000000069008025a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_36 ok_Table2_c31_39

private def t_Table2_c31_41 : NatCert :=
  .branch 92 t_Table2_c31_35 t_Table2_c31_40

private theorem ok_Table2_c31_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144041245c510411406d00c425b04100 9 t_Table2_c31_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11440002000100011406d00c425b04100)
    (m2 := 0x1040002000100010006900c425b04100)
    (m3 := 0x1040002000100010006900c021a00100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_35 ok_Table2_c31_40

private def t_Table2_c31_42 : NatCert :=
  (.leaf [0x1a3618037a148032047c7d025e620230760267836503353f020d0f02])

private theorem ok_Table2_c31_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9344000a440000000806500000510a000 8 t_Table2_c31_42 = true := by
  decide

private def t_Table2_c31_43 : NatCert :=
  (.leaf [0x7d3502367c1803678365033076020d0f023f3e025e6e02])

private theorem ok_Table2_c31_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8304040a040000000c06100000100a000 8 t_Table2_c31_43 = true := by
  decide

private def t_Table2_c31_44 : NatCert :=
  (.leaf [0x0818025a365430047d0167836503353f020d0f02446202])

private theorem ok_Table2_c31_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200000a404100010806100000100a100 8 t_Table2_c31_44 = true := by
  decide

private def t_Table2_c31_45 : NatCert :=
  (.leaf [0x7d013001361a18035e68027c807603678365030d0f02353f02])

private theorem ok_Table2_c31_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9304001a040000000806100000500a000 8 t_Table2_c31_45 = true := by
  decide

private def t_Table2_c31_46 : NatCert :=
  (.leaf [0x1a1836540480446e62045e685c22045a3076037c7d020e0d0f03836502, 0x3274140804])

private theorem ok_Table2_c31_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93050412454100010004500040510e100 8 t_Table2_c31_46 = true := by
  decide

private def t_Table2_c31_47 : NatCert :=
  (.leaf [0x365a30540468446e62045e40182204807c76037d3502678365030e0d0f03, 0x5c1a3e033214087404])

private theorem ok_Table2_c31_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305041a454100011406500040510e100 9 t_Table2_c31_47 = true := by
  decide

private def t_Table2_c31_48 : NatCert :=
  .branch 63 t_Table2_c31_46 t_Table2_c31_47

private theorem ok_Table2_c31_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305041a454100011c06500040510e100 9 t_Table2_c31_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305041a454100010004500040510e100)
    (m2 := 0x93050412454100010004500040510e100)
    (m3 := 0x93050412454100010004500040510e100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_46 ok_Table2_c31_47

private def t_Table2_c31_49 : NatCert :=
  .branch 80 t_Table2_c31_45 t_Table2_c31_48

private theorem ok_Table2_c31_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9305041a454110011c06500040510e100 9 t_Table2_c31_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9305041a040000000806500040510e100)
    (m2 := 0x9304001a040000000806100000510e100)
    (m3 := 0x9304001a040000000806100000500a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_45 ok_Table2_c31_48

private def t_Table2_c31_50 : NatCert :=
  .branch 122 t_Table2_c31_44 t_Table2_c31_49

private theorem ok_Table2_c31_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9345041a454110011c06500040510e100 9 t_Table2_c31_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200000a454110011c06500040510e100)
    (m2 := 0x8200000a404100011c06500040510e100)
    (m3 := 0x8200000a404100010806100000510e100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_44 ok_Table2_c31_49

private def t_Table2_c31_51 : NatCert :=
  .branch 86 t_Table2_c31_43 t_Table2_c31_50

private theorem ok_Table2_c31_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9345041a454510011c06500040510e100 9 t_Table2_c31_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9345040a040000001c06500040510e100)
    (m2 := 0x8304040a040000000c06100000510e100)
    (m3 := 0x8304040a040000000c06100000100a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_43 ok_Table2_c31_50

private def t_Table2_c31_52 : NatCert :=
  .branch 74 t_Table2_c31_42 t_Table2_c31_51

private theorem ok_Table2_c31_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9345041a454510411c06500040510e100 9 t_Table2_c31_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9345041a440000000806500040510e100)
    (m2 := 0x9344000a440000000806500000510e100)
    (m3 := 0x9344000a440000000806500000510a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_42 ok_Table2_c31_51

private def t_Table2_c31_53 : NatCert :=
  (.leaf [0x7c0130542603360818037d83020d650215012b670f2d04747602])

private theorem ok_Table2_c31_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8305000a000100000004128400120a100 8 t_Table2_c31_53 = true := by
  decide

private def t_Table2_c31_54 : NatCert :=
  (.leaf [0x7d0130013654187c04831d65037674022608440317353f03])

private theorem ok_Table2_c31_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830500020001000108061004021800100 8 t_Table2_c31_54 = true := by
  decide

private def t_Table2_c31_55 : NatCert :=
  (.leaf [0x300136547c18047d833503260844037674020d6502791502])

private theorem ok_Table2_c31_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832500020001000100061004001202100 8 t_Table2_c31_55 = true := by
  decide

private def t_Table2_c31_56 : NatCert :=
  (.leaf [0x7d352b03673f210317831d65047c1802363002397f0276740254264403])

private theorem ok_Table2_c31_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b05000a0001000108261084221800000 8 t_Table2_c31_56 = true := by
  decide

private def t_Table2_c31_57 : NatCert :=
  (.leaf [0x17831d650467153f030439611b7f0430013654187c0408264403767402, 0x216f3379042b0d7d3504])

private theorem ok_Table2_c31_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b25080a2001000108269084229a02108 9 t_Table2_c31_57 = true := by
  decide

private def t_Table2_c31_58 : NatCert :=
  .branch 9 t_Table2_c31_56 t_Table2_c31_57

private theorem ok_Table2_c31_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b25080a2001000108269084229a02308 9 t_Table2_c31_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b25080a2001000108269084221800000)
    (m2 := 0x8b25080a2001000108261084221800000)
    (m3 := 0x8b25080a0001000108261084221800000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_56 ok_Table2_c31_57

private def t_Table2_c31_59 : NatCert :=
  .branch 45 t_Table2_c31_55 t_Table2_c31_58

private theorem ok_Table2_c31_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b25080a2001000108269284229a02308 9 t_Table2_c31_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b25080a2001000100061004001a02308)
    (m2 := 0x8b25080a0001000100061004001202100)
    (m3 := 0x832500020001000100061004001202100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_55 ok_Table2_c31_58

private def t_Table2_c31_60 : NatCert :=
  .branch 15 t_Table2_c31_54 t_Table2_c31_59

private theorem ok_Table2_c31_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b25080a2001000108269284229a0a308 9 t_Table2_c31_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b25080a2001000108269284021800100)
    (m2 := 0x8b25080a2001000108061004021800100)
    (m3 := 0x8b2508020001000108061004021800100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_54 ok_Table2_c31_59

private def t_Table2_c31_61 : NatCert :=
  .branch 69 t_Table2_c31_53 t_Table2_c31_60

private theorem ok_Table2_c31_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b25080a2001000308269284229a0a308 9 t_Table2_c31_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b25080a2001000000041284229a0a308)
    (m2 := 0x8b05000a000100000004128400120a308)
    (m3 := 0x8305000a000100000004128400120a100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_53 ok_Table2_c31_60

private def t_Table2_c31_62 : NatCert :=
  (.leaf [0x18017d7c02353902171d6f031b0f2b033630021a543e4404])

private theorem ok_Table2_c31_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3000800000100010426108002d808000 8 t_Table2_c31_62 = true := by
  decide

private def t_Table2_c31_63 : NatCert :=
  (.leaf [0x176f1d03357d2b03365e7c18041b390f03266e023076023e01])

private theorem ok_Table2_c31_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3040c000400000004261084029808000 8 t_Table2_c31_63 = true := by
  decide

private def t_Table2_c31_64 : NatCert :=
  (.leaf [
    0x3e404a22046e685e62041d176f031b0f3903807c7a7604357d2b03,
    0x32502644041430081a040e54183604])

private theorem ok_Table2_c31_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x13440c10440110411426508442d90c100 9 t_Table2_c31_64 = true := by
  decide

private def t_Table2_c31_65 : NatCert :=
  .branch 86 t_Table2_c31_63 t_Table2_c31_64

private theorem ok_Table2_c31_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x13440c10440510411426508442d90c100 9 t_Table2_c31_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x13440c00040000001426508442d90c100)
    (m2 := 0x3040c00040000000426108402d90c100)
    (m3 := 0x3040c000400000004261084029808000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_63 ok_Table2_c31_64

private def t_Table2_c31_66 : NatCert :=
  .branch 116 t_Table2_c31_62 t_Table2_c31_65

private theorem ok_Table2_c31_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x13450c10440510411426508442d90c100 9 t_Table2_c31_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3000800040510411426508442d90c100)
    (m2 := 0x3000800000100010426508442d90c100)
    (m3 := 0x3000800000100010426108002d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_62 ok_Table2_c31_65

private def t_Table2_c31_67 : NatCert :=
  (.leaf [
    0x2d1b6109042b7d350d04171d8365041a3e44035a30025436187c04,
    0x3345796f0467213f03040f15397f04])

private theorem ok_Table2_c31_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b20080a204100030c26928022da0a208 9 t_Table2_c31_67 = true := by
  decide

private def t_Table2_c31_68 : NatCert :=
  (.leaf [0x6162027d7f83033e40025e54027c7a8076043539020d6502])

private theorem ok_Table2_c31_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4400026401000014220000000002000 8 t_Table2_c31_68 = true := by
  decide

private def t_Table2_c31_69 : NatCert :=
  (.leaf [0x797d02402202678365036f3533030d03025e54023e62027a7c807604])

private theorem ok_Table2_c31_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9364080a4401000014028000400002008 8 t_Table2_c31_69 = true := by
  decide

private def t_Table2_c31_70 : NatCert :=
  (.leaf [
    0x453f3935042b15670304170d1d65043e4022036162027a8076037c5e5403,
    0x0f332d6f047d83797f04])

private theorem ok_Table2_c31_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b64080a640100021c228280420a0a008 9 t_Table2_c31_70 = true := by
  decide

private def t_Table2_c31_71 : NatCert :=
  .branch 27 t_Table2_c31_69 t_Table2_c31_70

private theorem ok_Table2_c31_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b64080a640100021c228280428a0a008 9 t_Table2_c31_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b64080a640100021c228000400002008)
    (m2 := 0x9b64080a6401000014028000400002008)
    (m3 := 0x9b64080a4401000014028000400002008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_69 ok_Table2_c31_70

private def t_Table2_c31_72 : NatCert :=
  .branch 33 t_Table2_c31_68 t_Table2_c31_71

private theorem ok_Table2_c31_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b64080a640100021c228280628a0a008 9 t_Table2_c31_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b64080a640100021c220000000002008)
    (m2 := 0x9b64080a6401000014220000000002000)
    (m3 := 0x9b4400026401000014220000000002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_68 ok_Table2_c31_71

private def t_Table2_c31_73 : NatCert :=
  (.leaf [0x5e305a033e402203682662037d017c8076038365021501672b2d03])

private theorem ok_Table2_c31_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9304001a4440000014001284400200000 8 t_Table2_c31_73 = true := by
  decide

private def t_Table2_c31_74 : NatCert :=
  (.leaf [0x151b397f043e44620340685e22045a2630032d090303807c7603357d02, 0x3f21337904])

private theorem ok_Table2_c31_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1b240010444000011c229204608200208 8 t_Table2_c31_74 = true := by
  decide

private def t_Table2_c31_75 : NatCert :=
  (.leaf [
    0x62443e032b7d8335042d6f0903046840225e045a302603807c7603,
    0x3f15796704391b617f042117331d04])

private theorem ok_Table2_c31_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b240818644000011c229284628a00208 9 t_Table2_c31_75 = true := by
  decide

private def t_Table2_c31_76 : NatCert :=
  .branch 101 t_Table2_c31_74 t_Table2_c31_75

private theorem ok_Table2_c31_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b24081a644000011c229284628a00208 9 t_Table2_c31_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b240010444000011c229284628a00208)
    (m2 := 0x1b240010444000011c229284628a00208)
    (m3 := 0x1b240010444000011c229204608200208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_74 ok_Table2_c31_75

private def t_Table2_c31_77 : NatCert :=
  .branch 69 t_Table2_c31_73 t_Table2_c31_76

private theorem ok_Table2_c31_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b24081a644000031c229284628a00208 9 t_Table2_c31_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b24081a6440000014001284628a00208)
    (m2 := 0x9b04001a4440000014001284400200208)
    (m3 := 0x9304001a4440000014001284400200000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_73 ok_Table2_c31_76

private def t_Table2_c31_78 : NatCert :=
  (.leaf [0x7c01176f1d033635025e1822037a14023076020d09021b7f02])

private theorem ok_Table2_c31_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94408000400000000061000429902200 8 t_Table2_c31_78 = true := by
  decide

private def t_Table2_c31_79 : NatCert :=
  (.leaf [0x6e011d016f090217350d03451b7f031a6202807c027a402203])

private theorem ok_Table2_c31_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19400c00400000021002000042c802200 8 t_Table2_c31_79 = true := by
  decide

private def t_Table2_c31_80 : NatCert :=
  (.leaf [0x1d016f3502090d02171802363002451b7f03544a02266202])

private theorem ok_Table2_c31_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80008004001004200061004029802200 8 t_Table2_c31_80 = true := by
  decide

private def t_Table2_c31_81 : NatCert :=
  (.leaf [0x5e01406e4a031d01173502225032030d09026f457f037c7602])

private theorem ok_Table2_c31_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9040c000400104210024000420802200 8 t_Table2_c31_81 = true := by
  decide

private def t_Table2_c31_82 : NatCert :=
  (.leaf [0x326e260380625603503e4a031d016f7f02451b0903350d02307602])

private theorem ok_Table2_c31_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18040c004004104204025004028002200 8 t_Table2_c31_82 = true := by
  decide

private def t_Table2_c31_83 : NatCert :=
  (.leaf [0x505662140454365e30041d016f173503451b7f03090d02807c7603, 0x26326e03403e4a2204])

private theorem ok_Table2_c31_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19040c004405104214065004428902200 9 t_Table2_c31_83 = true := by
  decide

private def t_Table2_c31_84 : NatCert :=
  .branch 24 t_Table2_c31_82 t_Table2_c31_83

private theorem ok_Table2_c31_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19040c004405104214065004429902200 9 t_Table2_c31_84 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19040c004405104214065004028002200)
    (m2 := 0x19040c004405104204025004028002200)
    (m3 := 0x19040c004004104204025004028002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_82 ok_Table2_c31_83

private def t_Table2_c31_85 : NatCert :=
  .branch 26 t_Table2_c31_81 t_Table2_c31_84

private theorem ok_Table2_c31_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19040c00440510421406500442d902200 9 t_Table2_c31_85 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19040c004405104214065000420802200)
    (m2 := 0x19040c004405104210024000420802200)
    (m3 := 0x19040c000400104210024000420802200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_81 ok_Table2_c31_84

private def t_Table2_c31_86 : NatCert :=
  .branch 122 t_Table2_c31_80 t_Table2_c31_85

private theorem ok_Table2_c31_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19440c00440510421406500442d902200 9 t_Table2_c31_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8000800440510421406500442d902200)
    (m2 := 0x8000800400100421406500442d902200)
    (m3 := 0x8000800400100420006100402d902200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_80 ok_Table2_c31_85

private def t_Table2_c31_87 : NatCert :=
  .branch 90 t_Table2_c31_79 t_Table2_c31_86

private theorem ok_Table2_c31_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19440c00444510421406500442d902200 9 t_Table2_c31_87 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19440c00400000021406500442d902200)
    (m2 := 0x19400c00400000021002000042d902200)
    (m3 := 0x19400c00400000021002000042c802200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_79 ok_Table2_c31_86

private def t_Table2_c31_88 : NatCert :=
  .branch 68 t_Table2_c31_78 t_Table2_c31_87

private theorem ok_Table2_c31_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19440c00444510431406500442d902200 9 t_Table2_c31_88 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19440c00444000000006100442d902200)
    (m2 := 0x194408000400000000061000429902200)
    (m3 := 0x94408000400000000061000429902200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_78 ok_Table2_c31_87

private def t_Table2_c31_89 : NatCert :=
  (.leaf [0x7d35027c365e18043076027a1402617f39038365020d0902])

private theorem ok_Table2_c31_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b4400022400000000261000001102200 8 t_Table2_c31_89 = true := by
  decide

private def t_Table2_c31_90 : NatCert :=
  (.leaf [0x7d61026e01807f0262681a037a7c40033539028365020d0902])

private theorem ok_Table2_c31_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4004126000000010220000004002200 8 t_Table2_c31_90 = true := by
  decide

private def t_Table2_c31_91 : NatCert :=
  (.leaf [0x7d350230017f3902836502616202264a02543618030d0902])

private theorem ok_Table2_c31_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a0000026001004000261004001002200 8 t_Table2_c31_91 = true := by
  decide

private def t_Table2_c31_92 : NatCert :=
  (.leaf [0x7d617f035e01404a023539028365026e5032030d09027c7602])

private theorem ok_Table2_c31_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0404022400104010224000000002200 8 t_Table2_c31_92 = true := by
  decide

private def t_Table2_c31_93 : NatCert :=
  (.leaf [0x6226506e0432805603683e4a03617d7f033539028365020d0902307602])

private theorem ok_Table2_c31_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0404126004104004225004000002200 8 t_Table2_c31_93 = true := by
  decide

private def t_Table2_c31_94 : NatCert :=
  (.leaf [0x503256140454365e30047d617f03807c76033539028365020d0902, 0x62266e03403e4a6804])

private theorem ok_Table2_c31_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0404126405104014265004000102200 9 t_Table2_c31_94 = true := by
  decide

private def t_Table2_c31_95 : NatCert :=
  .branch 24 t_Table2_c31_93 t_Table2_c31_94

private theorem ok_Table2_c31_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0404126405104014265004001102200 9 t_Table2_c31_95 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0404126405104014265004000002200)
    (m2 := 0x9b0404126405104004225004000002200)
    (m3 := 0x9b0404126004104004225004000002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_93 ok_Table2_c31_94

private def t_Table2_c31_96 : NatCert :=
  .branch 26 t_Table2_c31_92 t_Table2_c31_95

private theorem ok_Table2_c31_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0404126405104014265004005102200 9 t_Table2_c31_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0404126405104014265000000002200)
    (m2 := 0x9b0404126405104010224000000002200)
    (m3 := 0x9b0404022400104010224000000002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_92 ok_Table2_c31_95

private def t_Table2_c31_97 : NatCert :=
  .branch 122 t_Table2_c31_91 t_Table2_c31_96

private theorem ok_Table2_c31_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4404126405104014265004005102200 9 t_Table2_c31_97 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a0000026405104014265004005102200)
    (m2 := 0x8a0000026001004014265004005102200)
    (m3 := 0x8a0000026001004000261004005102200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_91 ok_Table2_c31_96

private def t_Table2_c31_98 : NatCert :=
  .branch 90 t_Table2_c31_90 t_Table2_c31_97

private theorem ok_Table2_c31_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4404126445104014265004005102200 9 t_Table2_c31_98 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4404126000000014265004005102200)
    (m2 := 0x9b4004126000000010220000005102200)
    (m3 := 0x9b4004126000000010220000004002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_90 ok_Table2_c31_97

private def t_Table2_c31_99 : NatCert :=
  .branch 68 t_Table2_c31_89 t_Table2_c31_98

private theorem ok_Table2_c31_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4404126445104114265004005102200 9 t_Table2_c31_99 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4404126440000000261004005102200)
    (m2 := 0x9b4400022400000000261000001102200)
    (m3 := 0x8b4400022400000000261000001102200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_89 ok_Table2_c31_98

private def t_Table2_c31_100 : NatCert :=
  (.leaf [0x7d83021d650d036f354503612d025e18025601403e027c7a807604])

private theorem ok_Table2_c31_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934408022404000214020200021002000 8 t_Table2_c31_100 = true := by
  decide

private def t_Table2_c31_101 : NatCert :=
  (.leaf [0x0d2b797d040f2d090304171d836504185e02403f3e037c76027a805603, 0x45356f33047f611b3904])

private theorem ok_Table2_c31_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640802240400021c22828002980a208 9 t_Table2_c31_101 = true := by
  decide

private def t_Table2_c31_102 : NatCert :=
  .branch 21 t_Table2_c31_100 t_Table2_c31_101

private theorem ok_Table2_c31_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640802240400021c228280029a0a208 9 t_Table2_c31_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640802240400021c228280021002000)
    (m2 := 0x9b6408022404000214020200021002000)
    (m3 := 0x9b6408022404000214020200021002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_100 ok_Table2_c31_101

private def t_Table2_c31_103 : NatCert :=
  (.leaf [0x33453935040f091503047d2b8379045e367c18043076026f6e025601, 0x17651d0d042d7f1b6104])

private theorem ok_Table2_c31_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b240c022404000200269280029a0a208 9 t_Table2_c31_103 = true := by
  decide

private def t_Table2_c31_104 : NatCert :=
  (.leaf [0x33453539041a54026162022b0d797d042d6f090304171d836504807602, 0x0f157f1b045a143203])

private theorem ok_Table2_c31_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a240802604100020022c28002cb0a208 9 t_Table2_c31_104 = true := by
  decide

private def t_Table2_c31_105 : NatCert :=
  (.leaf [0x506e4462047c7d020d03025e5418360456684a22042b8365035a307603, 0x801a147a047f1b02])

private theorem ok_Table2_c31_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b440412444510410004108040d102008 9 t_Table2_c31_105 = true := by
  decide

private def t_Table2_c31_106 : NatCert :=
  (.leaf [0x0d0162610254305e36041b39153f042b7d830356684a22047a807c7604, 0x5a503244041a181403])

private theorem ok_Table2_c31_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93440010644510410824508040d302000 9 t_Table2_c31_106 = true := by
  decide

private def t_Table2_c31_107 : NatCert :=
  (.leaf [0x45393f35042d0f610904170d1d65045a5e026e4a02502232037c7602, 0x837d797f042b150303])

private theorem ok_Table2_c31_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b2404022440104208224280420a0a208 9 t_Table2_c31_107 = true := by
  decide

private def t_Table2_c31_108 : NatCert :=
  (.leaf [
    0x45393f35045e365418046856224a040f1509030483171d6504807a7c7604,
    0x0d7d792b045a143032042d1b617f0450446e6204])

private theorem ok_Table2_c31_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b6404126445104308265280429b0a208 10 t_Table2_c31_108 = true := by
  decide

private def t_Table2_c31_109 : NatCert :=
  .branch 26 t_Table2_c31_107 t_Table2_c31_108

private theorem ok_Table2_c31_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640412644510430826528042db0a208 10 t_Table2_c31_109 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b6404126445104308265280420a0a208)
    (m2 := 0x9b6404126445104208224280420a0a208)
    (m3 := 0x9b6404022440104208224280420a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_107 ok_Table2_c31_108

private def t_Table2_c31_110 : NatCert :=
  .branch 111 t_Table2_c31_106 t_Table2_c31_109

private theorem ok_Table2_c31_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510430826528042db0a208 10 t_Table2_c31_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93440010644510430826528042db0a208)
    (m2 := 0x93440010644510410826528042db0a208)
    (m3 := 0x93440010644510410824508040d30a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_106 ok_Table2_c31_109

private def t_Table2_c31_111 : NatCert :=
  .branch 51 t_Table2_c31_105 t_Table2_c31_110

private theorem ok_Table2_c31_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510430826d28042db0a208 10 t_Table2_c31_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c12644510410004108042db0a208)
    (m2 := 0x9b640c12444510410004108040d102008)
    (m3 := 0x9b440412444510410004108040d102008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_105 ok_Table2_c31_110

private def t_Table2_c31_112 : NatCert :=
  .branch 64 t_Table2_c31_104 t_Table2_c31_111

private theorem ok_Table2_c31_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510431826d28042db0a208 10 t_Table2_c31_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c12644500020022c28042db0a208)
    (m2 := 0x9b640802604100020022c28002cb0a208)
    (m3 := 0x9a240802604100020022c28002cb0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_104 ok_Table2_c31_111

private def t_Table2_c31_113 : NatCert :=
  .branch 62 t_Table2_c31_103 t_Table2_c31_112

private theorem ok_Table2_c31_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510431c26d28042db0a208 10 t_Table2_c31_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c12644500020026928042db0a208)
    (m2 := 0x9b640c022404000200269280029a0a208)
    (m3 := 0x8b240c022404000200269280029a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_103 ok_Table2_c31_112

private def t_Table2_c31_114 : NatCert :=
  .branch 38 t_Table2_c31_102 t_Table2_c31_113

private theorem ok_Table2_c31_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510431c26d28442db0a208 10 t_Table2_c31_114 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c12644510431c228280029a0a208)
    (m2 := 0x9b640c12640400021c228280029a0a208)
    (m3 := 0x9b640802240400021c228280029a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_102 ok_Table2_c31_113

private def t_Table2_c31_115 : NatCert :=
  .branch 33 t_Table2_c31_99 t_Table2_c31_114

private theorem ok_Table2_c31_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c12644510431c26d28462db0a208 10 t_Table2_c31_115 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c12644510431c265004005102208)
    (m2 := 0x9b640c126445104114265004005102200)
    (m3 := 0x9b4404126445104114265004005102200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_99 ok_Table2_c31_114

private def t_Table2_c31_116 : NatCert :=
  .branch 103 t_Table2_c31_88 t_Table2_c31_115

private theorem ok_Table2_c31_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c1a644510431c26d28462db0a208 10 t_Table2_c31_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b440c00444510431c26d28462db0a208)
    (m2 := 0x19440c00444510431406528462db0a208)
    (m3 := 0x19440c00444510431406500442d902208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_88 ok_Table2_c31_115

private def t_Table2_c31_117 : NatCert :=
  .branch 14 t_Table2_c31_77 t_Table2_c31_116

private theorem ok_Table2_c31_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c1a644510431c26d28462db0e208 10 t_Table2_c31_117 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c1a644510431c26d284628a00208)
    (m2 := 0x9b640c1a644510431c229284628a00208)
    (m3 := 0x9b640c1a644000031c229284628a00208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_77 ok_Table2_c31_116

private def t_Table2_c31_118 : NatCert :=
  .branch 8 t_Table2_c31_72 t_Table2_c31_117

private theorem ok_Table2_c31_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b640c1a644510431c26d28462db0e308 10 t_Table2_c31_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b640c1a644510431c26d284628a0a008)
    (m2 := 0x9b640c1a644510431c228280628a0a008)
    (m3 := 0x9b640c1a640100021c228280628a0a008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_72 ok_Table2_c31_117

private def t_Table2_c31_119 : NatCert :=
  .branch 116 t_Table2_c31_67 t_Table2_c31_118

private theorem ok_Table2_c31_119 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b650c1a644510431c26d28462db0e308 10 t_Table2_c31_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b20080a244510431c26d28462db0e308)
    (m2 := 0x8b20080a204100030c26d28462db0e308)
    (m3 := 0x8b20080a204100030c26928022db0e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_67 ok_Table2_c31_118

private def t_Table2_c31_120 : NatCert :=
  .branch 91 t_Table2_c31_66 t_Table2_c31_119

private theorem ok_Table2_c31_120 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b650c1a64c510431c26d28462db0e308 10 t_Table2_c31_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b650c10440510431c26d28462db0e308)
    (m2 := 0x13450c10440510411426508462db0e308)
    (m3 := 0x13450c10440510411426508442d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_66 ok_Table2_c31_119

private def t_Table2_c31_121 : NatCert :=
  .branch 92 t_Table2_c31_61 t_Table2_c31_120

private theorem ok_Table2_c31_121 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b650c1a65c510431c26d28462db0e308 10 t_Table2_c31_121 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b65080a200100031c26d28462db0e308)
    (m2 := 0x8b25080a200100030826928462db0e308)
    (m3 := 0x8b25080a2001000308269284229a0a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_61 ok_Table2_c31_120

private def t_Table2_c31_122 : NatCert :=
  .branch 39 t_Table2_c31_52 t_Table2_c31_121

private theorem ok_Table2_c31_122 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b650c1a65c510431c26d28c62db0e308 10 t_Table2_c31_122 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b650c1a65c510431c06500040510e308)
    (m2 := 0x9b650c1a654510411c06500040510e100)
    (m3 := 0x9345041a454510411c06500040510e100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_52 ok_Table2_c31_121

private def t_Table2_c31_123 : NatCert :=
  .branch 115 t_Table2_c31_41 t_Table2_c31_122

private theorem ok_Table2_c31_123 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b658c1a65c510431c26d28c62db0e308 10 t_Table2_c31_123 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1144041245c510431c26d28c62db0e308)
    (m2 := 0x1144041245c510411426d28c62db0e308)
    (m3 := 0x1144041245c510411406d00c425b0e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_41 ok_Table2_c31_122

private def t_Table2_c31_124 : NatCert :=
  .branch 32 t_Table2_c31_34 t_Table2_c31_123

private theorem ok_Table2_c31_124 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b658c1a65c510431c26d28c72db0e308 10 t_Table2_c31_124 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b658c1a65c510431c268288029a0a308)
    (m2 := 0x9b658c1a65c4100218228288029a0a308)
    (m3 := 0x9b65880a2484100218228288029a0a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_34 ok_Table2_c31_123

private def t_Table2_c31_125 : NatCert :=
  .branch 120 t_Table2_c31_29 t_Table2_c31_124

private theorem ok_Table2_c31_125 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b758c1a65c510431c26d28c72db0e308 10 t_Table2_c31_125 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a00880a65c510431c26d28c72db0e308)
    (m2 := 0x9a00880a248400021c26d28c72db0e308)
    (m3 := 0x9a00880a248400021822828862db0e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_29 ok_Table2_c31_124

private def t_Table2_c31_126 : NatCert :=
  .branch 109 t_Table2_c31_28 t_Table2_c31_125

private theorem ok_Table2_c31_126 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b758e1a65c510431c26d28c72db0e308 10 t_Table2_c31_126 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x91550012454510431c26d28c72db0e308)
    (m2 := 0x11550012454510411406d28c72db0e308)
    (m3 := 0x11550012454510411406520472590e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_28 ok_Table2_c31_125

private def t_Table2_c31_127 : NatCert :=
  .branch 114 t_Table2_c31_19 t_Table2_c31_126

private theorem ok_Table2_c31_127 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b75ce1a65c510431c26d28c72db0e308 10 t_Table2_c31_127 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a600a0a25c510431c26d28c72db0e308)
    (m2 := 0x9a600a0a24c010021826d28c72db0e308)
    (m3 := 0x9a600a0a24c010021822c28c629b0e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_19 ok_Table2_c31_126

private def t_Table2_c31_128 : NatCert :=
  .branch 44 t_Table2_c31_12 t_Table2_c31_127

private theorem ok_Table2_c31_128 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b75ce1a65c510431c26d38c72db0e308 10 t_Table2_c31_128 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b75ce1a65c5104318228008229b0e308)
    (m2 := 0x9b75ce1a6580000318228008229b0a208)
    (m3 := 0x9b348a0a6580000318228008229b0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c31_12 ok_Table2_c31_127

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_31`. -/
theorem Table2_132_chunk_31 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b75ce1a65c510431c26d38c72db0e308 10 c = true :=
  ⟨t_Table2_c31_128, ok_Table2_c31_128⟩

end ForbiddenDifferences
