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
# Branch-and-Bound Certificates for Table2 (Part 17)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c38_0 : NatCert :=
  (.leaf [0x305e404c04682002185a0803787c7603191f67032f23571104])

private theorem ok_Table2_c38_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11400180448010010001800983020100 8 t_Table2_c38_0 = true := by
  decide

private def t_Table2_c38_1 : NatCert :=
  (.leaf [0x4c30025a0850033f01405e187c046820021b192b03235702])

private theorem ok_Table2_c38_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1000010044811001800108090b000100 8 t_Table2_c38_1 = true := by
  decide

private def t_Table2_c38_2 : NatCert :=
  (.leaf [0x305e025a0818037c76027d0d021307232f044c405003835b670378682003])

private theorem ok_Table2_c38_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8314001804c0110010001800901082180 8 t_Table2_c38_2 = true := by
  decide

private def t_Table2_c38_3 : NatCert :=
  (.leaf [
    0x232f113f04407c185e04675b6157044c307603682002785a085004,
    0x1f194325040731130d047d492b8304])

private theorem ok_Table2_c38_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8314001824c81120980038829830a2180 9 t_Table2_c38_3 = true := by
  decide

private def t_Table2_c38_4 : NatCert :=
  .branch 27 t_Table2_c38_2 t_Table2_c38_3

private theorem ok_Table2_c38_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8314001824c811209800388298b0a2180 9 t_Table2_c38_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8314001824c8112098003800901082180)
    (m2 := 0x8314001824c8110010001800901082180)
    (m3 := 0x8314001804c0110010001800901082180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_2 ok_Table2_c38_3

private def t_Table2_c38_5 : NatCert :=
  .branch 119 t_Table2_c38_1 t_Table2_c38_4

private theorem ok_Table2_c38_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x831c001824c811209800388298b0a2180 9 t_Table2_c38_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x100001024c811209800388298b0a2180)
    (m2 := 0x1000010044811001800388298b0a2180)
    (m3 := 0x1000010044811001800108090b0a2180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_1 ok_Table2_c38_4

private def t_Table2_c38_6 : NatCert :=
  .branch 79 t_Table2_c38_0 t_Table2_c38_5

private theorem ok_Table2_c38_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x831c001824c819209800388298b0a2180 9 t_Table2_c38_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x831c0018044801001000388298b0a2180)
    (m2 := 0x114001804480100100018009830a2180)
    (m3 := 0x11400180448010010001800983020100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_0 ok_Table2_c38_5

private def t_Table2_c38_7 : NatCert :=
  (.leaf [
    0x0d497d3704561a8003224c405e042f23113f04675b1f83041b61395704,
    0x254319032b2c0213314f0704])

private theorem ok_Table2_c38_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92000008248c092098282982c8e0a2080 9 t_Table2_c38_7 = true := by
  decide

private def t_Table2_c38_8 : NatCert :=
  (.leaf [0x303602181902231102082c74037c76022f13310326544403576102])

private theorem ok_Table2_c38_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x105000020090001000439048030a0100 8 t_Table2_c38_8 = true := by
  decide

private def t_Table2_c38_9 : NatCert :=
  (.leaf [0x185e023626023031022f2311037c760213196103203e02])

private theorem ok_Table2_c38_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104000024000000040438049030a0000 8 t_Table2_c38_9 = true := by
  decide

private def t_Table2_c38_10 : NatCert :=
  (.leaf [0x740122404c5e0450325a03231102132f3103767c02576102])

private theorem ok_Table2_c38_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10500002448110010006800c000a0000 8 t_Table2_c38_10 = true := by
  decide

private def t_Table2_c38_11 : NatCert :=
  (.leaf [0x4c625e0319610218140223115703807c7603404402132f3103])

private theorem ok_Table2_c38_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104000064080101100028008031a0000 8 t_Table2_c38_11 = true := by
  decide

private def t_Table2_c38_12 : NatCert :=
  (.leaf [
    0x726862440436540e18047a807c76042f572311043032310313196103,
    0x502608740414203e5a04404c225e04])

private theorem ok_Table2_c38_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114540106449110114047804d031a4100 9 t_Table2_c38_12 = true := by
  decide

private def t_Table2_c38_13 : NatCert :=
  .branch 44 t_Table2_c38_11 t_Table2_c38_12

private theorem ok_Table2_c38_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114540106449110114047904d031a4100 9 t_Table2_c38_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1145401064491101100028008031a4100)
    (m2 := 0x1145401064080101100028008031a0000)
    (m3 := 0x1104000064080101100028008031a0000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_11 ok_Table2_c38_12

private def t_Table2_c38_14 : NatCert :=
  .branch 26 t_Table2_c38_10 t_Table2_c38_13

private theorem ok_Table2_c38_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114540106449110114047904d071a4100 9 t_Table2_c38_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114540106449110114047800c000a0000)
    (m2 := 0x114540106449110010006800c000a0000)
    (m3 := 0x114500002448110010006800c000a0000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_10 ok_Table2_c38_13

private def t_Table2_c38_15 : NatCert :=
  .branch 86 t_Table2_c38_9 t_Table2_c38_14

private theorem ok_Table2_c38_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11454010644d110114047904d071a4100 9 t_Table2_c38_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114540002400000014047904d071a4100)
    (m2 := 0x104000024000000040438049071a4100)
    (m3 := 0x104000024000000040438049030a0000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_9 ok_Table2_c38_14

private def t_Table2_c38_16 : NatCert :=
  .branch 92 t_Table2_c38_8 t_Table2_c38_15

private theorem ok_Table2_c38_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11454010654d110114047904d071a4100 9 t_Table2_c38_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114540002009000114047904d071a4100)
    (m2 := 0x10500002009000100043904d071a4100)
    (m3 := 0x105000020090001000439048030a0100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_8 ok_Table2_c38_15

private def t_Table2_c38_17 : NatCert :=
  (.leaf [
    0x7d2b0d3704404c5e18042f113f0319132383047a7c7603391b615704,
    0x4f77315b0456087450046743250704])

private theorem ok_Table2_c38_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834d0008248c19009828288280b0a2180 9 t_Table2_c38_17 = true := by
  decide

private def t_Table2_c38_18 : NatCert :=
  (.leaf [0x19372b7d042f112307041f675b830443611b390436185e032526023f3e02, 0x0d13314f04])

private theorem ok_Table2_c38_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x82000008248008008c2c288688b0a2080 8 t_Table2_c38_18 = true := by
  decide

private def t_Table2_c38_19 : NatCert :=
  (.leaf [0x4337611b041f675b83042f233911047c185e03363026033f3e02, 0x4f31022513777d04192b070d04])

private theorem ok_Table2_c38_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x83080008248008008c2c388688b0a2080 9 t_Table2_c38_19 = true := by
  decide

private def t_Table2_c38_20 : NatCert :=
  .branch 118 t_Table2_c38_18 t_Table2_c38_19

private theorem ok_Table2_c38_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c0008248008008c2c388688b0a2080 9 t_Table2_c38_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x82000008248008008c2c388688b0a2080)
    (m2 := 0x82000008248008008c2c388688b0a2080)
    (m3 := 0x82000008248008008c2c288688b0a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_18 ok_Table2_c38_19

private def t_Table2_c38_21 : NatCert :=
  (.leaf [0x22744c4a04505a32033f0123395703405e7c03372b02])

private theorem ok_Table2_c38_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10100000448114018284080c00000000 8 t_Table2_c38_21 = true := by
  decide

private def t_Table2_c38_22 : NatCert :=
  (.leaf [0x404a02744c225e04505a32033f4302767c02395702672b02])

private theorem ok_Table2_c38_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10500080448114098204080400000000 8 t_Table2_c38_22 = true := by
  decide

private def t_Table2_c38_23 : NatCert :=
  (.leaf [
    0x315b1f83042f23113f046761395704405e0222744c4a04505a32037c7602,
    0x4f432507042b0d7d3704])

private theorem ok_Table2_c38_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8305000824c8194098286882c80022080 9 t_Table2_c38_23 = true := by
  decide

private def t_Table2_c38_24 : NatCert :=
  .branch 19 t_Table2_c38_22 t_Table2_c38_23

private theorem ok_Table2_c38_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8305000824c8194098286882c800a2080 9 t_Table2_c38_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8305000824c8194098286880400000000)
    (m2 := 0x8305000824c8194098204080400000000)
    (m3 := 0x830500080448114098204080400000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_22 ok_Table2_c38_23

private def t_Table2_c38_25 : NatCert :=
  .branch 119 t_Table2_c38_21 t_Table2_c38_24

private theorem ok_Table2_c38_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830d000824c8194098286882c800a2080 9 t_Table2_c38_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x101000024c8194098286882c800a2080)
    (m2 := 0x10100000448114018286882c800a2080)
    (m3 := 0x10100000448114018284080c000a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_21 ok_Table2_c38_24

private def t_Table2_c38_26 : NatCert :=
  (.leaf [0x257d3703192b0d070413771f830431300236187c035444025a5c02615702])

private theorem ok_Table2_c38_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8308000021490001000c3082083082080 8 t_Table2_c38_26 = true := by
  decide

private def t_Table2_c38_27 : NatCert :=
  (.leaf [
    0x7d672b83042339115704312f30034344025436187c045a3e5c03,
    0x19131f5b04774f070d042561371b04])

private theorem ok_Table2_c38_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8308000821c90801842c388288b0a2080 9 t_Table2_c38_27 = true := by
  decide

private def t_Table2_c38_28 : NatCert :=
  .branch 63 t_Table2_c38_26 t_Table2_c38_27

private theorem ok_Table2_c38_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8308000821c908018c2c388288b0a2080 9 t_Table2_c38_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8308000821c90001000c308288b0a2080)
    (m2 := 0x8308000021490001000c3082083082080)
    (m3 := 0x8308000021490001000c3082083082080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_26 ok_Table2_c38_27

private def t_Table2_c38_29 : NatCert :=
  (.leaf [
    0x684c5e6204325c140e047a80767c043e403f034f31770339115703,
    0x50085a440472303654042c4a262204])

private theorem ok_Table2_c38_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c4010454919411c247104400124100 9 t_Table2_c38_29 = true := by
  decide

private def t_Table2_c38_30 : NatCert :=
  (.leaf [
    0x130d7d370436547c1804232f113f042b671f8304777602611b395704,
    0x0826302c04434402314f250704])

private theorem ok_Table2_c38_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c000820090801882c39868890a2180 9 t_Table2_c38_30 = true := by
  decide

private def t_Table2_c38_31 : NatCert :=
  (.leaf [
    0x684c5e62040818140e043e403f037a7c807604392311570467617d03,
    0x502c22034a447203545a263604])

private theorem ok_Table2_c38_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x13444018644911411c240104c01124100 9 t_Table2_c38_31 = true := by
  decide

private def t_Table2_c38_32 : NatCert :=
  (.leaf [0x2b0d7d3704365e18032f23113f04135b1f83047c807603611b395704, 0x7230026768027743250704])

private theorem ok_Table2_c38_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930c401824880000882c18828890a2080 9 t_Table2_c38_32 = true := by
  decide

private def t_Table2_c38_33 : NatCert :=
  (.leaf [
    0x77117d2f04131f23830461675b5704304c5e032526023618080e047c7602,
    0x4f070d2b04391b374304])

private theorem ok_Table2_c38_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c000824880900802c18868890a6180 9 t_Table2_c38_33 = true := by
  decide

private def t_Table2_c38_34 : NatCert :=
  (.leaf [0x111b393f044f7d2b830467615b570443440262140268224a037a807603, 0x77251f2f041323070d04])

private theorem ok_Table2_c38_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x924c00186088084188200882c881a2080 9 t_Table2_c38_34 = true := by
  decide

private def t_Table2_c38_35 : NatCert :=
  (.leaf [0x5e22184c044a54720e0444266862047a807c03403f021b2b370339235703, 0x143002085a2c3204])

private theorem ok_Table2_c38_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114040104449014118285184c09104100 9 t_Table2_c38_35 = true := by
  decide

private def t_Table2_c38_36 : NatCert :=
  (.leaf [0x2c2b02260830320467433f03540e180368447262041b395703807a7c7604, 0x5a5e024c40224a04])

private theorem ok_Table2_c38_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114440184449014198205184409004100 9 t_Table2_c38_36 = true := by
  decide

private def t_Table2_c38_37 : NatCert :=
  (.leaf [0x4f432507040d7d3703446202391b615704675b1f83047c807603, 0x404c5e03141802232f113f04])

private theorem ok_Table2_c38_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930400086488090198280802889122080 9 t_Table2_c38_37 = true := by
  decide

private def t_Table2_c38_38 : NatCert :=
  (.leaf [0x407a682204720e027d0d37034c628003391b6157042b671f8304, 0x7c01434f250704232f113f04])

private theorem ok_Table2_c38_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934040186008090098280882c88026080 9 t_Table2_c38_38 = true := by
  decide

private def t_Table2_c38_39 : NatCert :=
  (.leaf [0x391b433704232f571104671f5b830461620214260832040e725403807602, 0x257d024f2b0d0704])

private theorem ok_Table2_c38_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x920440086089080080284886888126180 9 t_Table2_c38_39 = true := by
  decide

private def t_Table2_c38_40 : NatCert :=
  (.leaf [
    0x08321430042b0d7d3704724a540e04391b615704675b1f8304807a7c7604,
    0x26686244044c185e2204232f113f04434f250704])

private theorem ok_Table2_c38_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934440186489094188285886c89126180 10 t_Table2_c38_40 = true := by
  decide

private def t_Table2_c38_41 : NatCert :=
  .branch 64 t_Table2_c38_39 t_Table2_c38_40

private theorem ok_Table2_c38_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934440186489094198285886c89126180 10 t_Table2_c38_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934440186489080080284886c89126180)
    (m2 := 0x934440086089080080284886888126180)
    (m3 := 0x920440086089080080284886888126180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_39 ok_Table2_c38_40

private def t_Table2_c38_42 : NatCert :=
  .branch 90 t_Table2_c38_38 t_Table2_c38_41

private theorem ok_Table2_c38_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9344401864c9094198285886c89126180 10 t_Table2_c38_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934440186008090198285886c89126180)
    (m2 := 0x934040186008090098280882c89126180)
    (m3 := 0x934040186008090098280882c88026080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_38 ok_Table2_c38_41

private def t_Table2_c38_43 : NatCert :=
  .branch 44 t_Table2_c38_37 t_Table2_c38_42

private theorem ok_Table2_c38_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9344401864c9094198285986c89126180 10 t_Table2_c38_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9344401864c9094198280802889126180)
    (m2 := 0x934440186488090198280802889122080)
    (m3 := 0x930400086488090198280802889122080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_37 ok_Table2_c38_42

private def t_Table2_c38_44 : NatCert :=
  .branch 19 t_Table2_c38_36 t_Table2_c38_43

private theorem ok_Table2_c38_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9344401864c9094198285986c891a6180 10 t_Table2_c38_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9344401864c9094198285984409004100)
    (m2 := 0x9344401864c9094198205184409004100)
    (m3 := 0x934440184449014198205184409004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_36 ok_Table2_c38_43

private def t_Table2_c38_45 : NatCert :=
  .branch 119 t_Table2_c38_35 t_Table2_c38_44

private theorem ok_Table2_c38_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401864c9094198285986c891a6180 10 t_Table2_c38_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1140401064c9094198285986c891a6180)
    (m2 := 0x114040104449014118285986c891a6180)
    (m3 := 0x114040104449014118285184c091a6180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_35 ok_Table2_c38_44

private def t_Table2_c38_46 : NatCert :=
  .branch 54 t_Table2_c38_34 t_Table2_c38_45

private theorem ok_Table2_c38_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401864c90941982c5986c891a6180 10 t_Table2_c38_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c401864c9094188200882c891a6180)
    (m2 := 0x934c40186088084188200882c881a2080)
    (m3 := 0x924c00186088084188200882c881a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_34 ok_Table2_c38_45

private def t_Table2_c38_47 : NatCert :=
  .branch 62 t_Table2_c38_33 t_Table2_c38_46

private theorem ok_Table2_c38_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401864c909419c2c5986c891a6180 10 t_Table2_c38_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c401864c90900802c1886c891a6180)
    (m2 := 0x934c000824880900802c18868890a6180)
    (m3 := 0x830c000824880900802c18868890a6180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_33 ok_Table2_c38_46

private def t_Table2_c38_48 : NatCert :=
  .branch 80 t_Table2_c38_32 t_Table2_c38_47

private theorem ok_Table2_c38_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401864c919419c2c5986c891a6180 10 t_Table2_c38_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c401824880000882c5986c891a6180)
    (m2 := 0x930c401824880000882c18828891a6180)
    (m3 := 0x930c401824880000882c18828890a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_32 ok_Table2_c38_47

private def t_Table2_c38_49 : NatCert :=
  .branch 49 t_Table2_c38_31 t_Table2_c38_48

private theorem ok_Table2_c38_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401864c919419c2c7986c891a6180 10 t_Table2_c38_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c401864c919411c240104c091a6180)
    (m2 := 0x934c4018644911411c240104c01124100)
    (m3 := 0x13444018644911411c240104c01124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_31 ok_Table2_c38_48

private def t_Table2_c38_50 : NatCert :=
  .branch 92 t_Table2_c38_30 t_Table2_c38_49

private theorem ok_Table2_c38_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401865c919419c2c7986c891a6180 10 t_Table2_c38_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c4008200908019c2c7986c891a6180)
    (m2 := 0x830c000820090801882c3986c891a6180)
    (m3 := 0x830c000820090801882c39868890a2180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_30 ok_Table2_c38_49

private def t_Table2_c38_51 : NatCert :=
  .branch 25 t_Table2_c38_29 t_Table2_c38_50

private theorem ok_Table2_c38_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c401865c919419c2c7986c8b1a6180 10 t_Table2_c38_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c401865c919419c2c7904400124100)
    (m2 := 0x934c401865c919411c247104400124100)
    (m3 := 0x934c4010454919411c247104400124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_29 ok_Table2_c38_50

private def t_Table2_c38_52 : NatCert :=
  .branch 116 t_Table2_c38_28 t_Table2_c38_51

private theorem ok_Table2_c38_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934d401865c919419c2c7986c8b1a6180 10 t_Table2_c38_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8308000825c919419c2c7986c8b1a6180)
    (m2 := 0x8308000821c908018c2c7986c8b1a6180)
    (m3 := 0x8308000821c908018c2c388288b1a6180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_28 ok_Table2_c38_51

private def t_Table2_c38_53 : NatCert :=
  .branch 26 t_Table2_c38_25 t_Table2_c38_52

private theorem ok_Table2_c38_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934d401865c919419c2c7986c8f1a6180 10 t_Table2_c38_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934d401865c919419c2c7882c800a2080)
    (m2 := 0x934d401865c9194098286882c800a2080)
    (m3 := 0x934d000824c8194098286882c800a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_25 ok_Table2_c38_52

private def t_Table2_c38_54 : NatCert :=
  .branch 86 t_Table2_c38_20 t_Table2_c38_53

private theorem ok_Table2_c38_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934d401865cd19419c2c7986c8f1a6180 10 t_Table2_c38_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934d4008248008009c2c7986c8f1a6180)
    (m2 := 0x830c0008248008008c2c388688f1a6180)
    (m3 := 0x830c0008248008008c2c388688b0a2080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_20 ok_Table2_c38_53

private def t_Table2_c38_55 : NatCert :=
  .branch 32 t_Table2_c38_17 t_Table2_c38_54

private theorem ok_Table2_c38_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934d401865cd19419c2c7986d8f1a6180 10 t_Table2_c38_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934d401865cd19419c2c288280b0a2180)
    (m2 := 0x934d401865cc19009828288280b0a2180)
    (m3 := 0x934d0008248c19009828288280b0a2180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_17 ok_Table2_c38_54

private def t_Table2_c38_56 : NatCert :=
  .branch 73 t_Table2_c38_16 t_Table2_c38_55

private theorem ok_Table2_c38_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934d401865cd19619c2c7986d8f1a6180 10 t_Table2_c38_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934d4018654d110114047986d8f1a6180)
    (m2 := 0x91454010654d110114047904d071a6180)
    (m3 := 0x11454010654d110114047904d071a4100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_16 ok_Table2_c38_55

private def t_Table2_c38_57 : NatCert :=
  .branch 120 t_Table2_c38_7 t_Table2_c38_56

private theorem ok_Table2_c38_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935d401865cd19619c2c7986d8f1a6180 10 t_Table2_c38_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200000865cd19619c2c7986d8f1a6180)
    (m2 := 0x92000008248c09209c2c7986d8f1a6180)
    (m3 := 0x92000008248c092098282982c8f1a6180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_7 ok_Table2_c38_56

private def t_Table2_c38_58 : NatCert :=
  .branch 56 t_Table2_c38_6 t_Table2_c38_57

private theorem ok_Table2_c38_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935d401865cd19619c3c7986d8f1a6180 10 t_Table2_c38_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x935d401865cd192098003882d8f1a6180)
    (m2 := 0x935d401824c819209800388298b0a2180)
    (m3 := 0x831c001824c819209800388298b0a2180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c38_6 ok_Table2_c38_57

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_38`. -/
theorem Table2_132_chunk_38 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935d401865cd19619c3c7986d8f1a6180 10 c = true :=
  ⟨t_Table2_c38_58, ok_Table2_c38_58⟩

private def t_Table2_c39_0 : NatCert :=
  (.leaf [0x1a44203e045436187c040f011b7b1703434702])

private theorem ok_Table2_c39_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1800000000100098404000010d808000 8 t_Table2_c39_0 = true := by
  decide

private def t_Table2_c39_1 : NatCert :=
  (.leaf [0x2c01561a388004224c405e040f73021b7b1703434702])

private theorem ok_Table2_c39_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10808000040401089010010040c808000 8 t_Table2_c39_1 = true := by
  decide

private def t_Table2_c39_2 : NatCert :=
  (.leaf [0x7c365e03222c020e14027a4c76031817021b0f73037b4702])

private theorem ok_Table2_c39_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1c48000040001080004010040990c000 8 t_Table2_c39_2 = true := by
  decide

private def t_Table2_c39_3 : NatCert :=
  (.leaf [0x72544a0336081803202662030f73021b1702434702])

private theorem ok_Table2_c39_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xc0004001004880040004109808100 8 t_Table2_c39_3 = true := by
  decide

private def t_Table2_c39_4 : NatCert :=
  (.leaf [0x7b01365e02266e021817021b0f7303434702203e027c7602])

private theorem ok_Table2_c39_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18484000400000884040004109808000 8 t_Table2_c39_4 = true := by
  decide

private def t_Table2_c39_5 : NatCert :=
  (.leaf [0x4a0140224c5e04506e32037c76024347020f73027b1702])

private theorem ok_Table2_c39_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18484000400114890004000400808000 8 t_Table2_c39_5 = true := by
  decide

private def t_Table2_c39_6 : NatCert :=
  (.leaf [0x22502603184c405e04321480030f011b7b1703434702])

private theorem ok_Table2_c39_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x108000000400110890004004409908000 8 t_Table2_c39_6 = true := by
  decide

private def t_Table2_c39_7 : NatCert :=
  (.leaf [0x4a200e54042c6e6808043e381462043640185e044c80760373014301, 0x5026223204])

private theorem ok_Table2_c39_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100484104401114094144104501104100 8 t_Table2_c39_7 = true := by
  decide

private def t_Table2_c39_8 : NatCert :=
  (.leaf [0x3e14623804326e500804684c405e04807c76031817024347021b0f7303, 0x264a2c22040e36542004])

private theorem ok_Table2_c39_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11048410440111489414410450990c100 9 t_Table2_c39_8 = true := by
  decide

private def t_Table2_c39_9 : NatCert :=
  .branch 123 t_Table2_c39_7 t_Table2_c39_8

private theorem ok_Table2_c39_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11848410440111489414410450990c100 9 t_Table2_c39_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10048410440111489414410450990c100)
    (m2 := 0x10048410440111409414410450990c100)
    (m3 := 0x10048410440111409414410450990c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_7 ok_Table2_c39_8

private def t_Table2_c39_10 : NatCert :=
  .branch 114 t_Table2_c39_6 t_Table2_c39_9

private theorem ok_Table2_c39_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1184c410440111489414410450990c100 9 t_Table2_c39_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10800000040111489414410450990c100)
    (m2 := 0x10800000040011089014410450990c100)
    (m3 := 0x10800000040011089000400440990c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_6 ok_Table2_c39_9

private def t_Table2_c39_11 : NatCert :=
  .branch 26 t_Table2_c39_5 t_Table2_c39_10

private theorem ok_Table2_c39_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1184c410440111489414410450d90c100 9 t_Table2_c39_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1184c4104401114894144000400808000)
    (m2 := 0x1184c4104401114890004000400808000)
    (m3 := 0x118484000400114890004000400808000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_5 ok_Table2_c39_10

private def t_Table2_c39_12 : NatCert :=
  .branch 86 t_Table2_c39_4 t_Table2_c39_11

private theorem ok_Table2_c39_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1184c410440511489414410450d90c100 9 t_Table2_c39_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1184c400040000089414410450d90c100)
    (m2 := 0x1848400040000088404000410d90c100)
    (m3 := 0x18484000400000884040004109808000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_4 ok_Table2_c39_11

private def t_Table2_c39_13 : NatCert :=
  .branch 122 t_Table2_c39_3 t_Table2_c39_12

private theorem ok_Table2_c39_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c4c410440511489414410450d90c100 9 t_Table2_c39_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc000440511489414410450d90c100)
    (m2 := 0xc000400100489414410450d90c100)
    (m3 := 0xc000400100488004000410d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_3 ok_Table2_c39_12

private def t_Table2_c39_14 : NatCert :=
  .branch 68 t_Table2_c39_2 t_Table2_c39_13

private theorem ok_Table2_c39_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c4c410440511499414410450d90c100 9 t_Table2_c39_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11c4c410440001080004010450d90c100)
    (m2 := 0x11c48000040001080004010040990c100)
    (m3 := 0x1c48000040001080004010040990c000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_2 ok_Table2_c39_13

private def t_Table2_c39_15 : NatCert :=
  .branch 120 t_Table2_c39_1 t_Table2_c39_14

private theorem ok_Table2_c39_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11d4c410440511499414410450d90c100 9 t_Table2_c39_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10808000440511499414410450d90c100)
    (m2 := 0x10808000040401089414410450d90c100)
    (m3 := 0x10808000040401089010010040d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_1 ok_Table2_c39_14

private def t_Table2_c39_16 : NatCert :=
  .branch 116 t_Table2_c39_0 t_Table2_c39_15

private theorem ok_Table2_c39_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11d5c410440511499414410450d90c100 9 t_Table2_c39_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1800000040511499414410450d90c100)
    (m2 := 0x1800000000100098414410450d90c100)
    (m3 := 0x1800000000100098404000010d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_0 ok_Table2_c39_15

private def t_Table2_c39_17 : NatCert :=
  (.leaf [
    0x29470b630441537d43042b250f730481800256381a2c04224c405e04,
    0x1d3b0239111b7b041707230504])

private theorem ok_Table2_c39_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3280800084048108b0b001a2c2c8288a0 9 t_Table2_c39_17 = true := by
  decide

private def t_Table2_c39_18 : NatCert :=
  (.leaf [
    0x41072b033b478163041b25430f04187c02543630031a20443e04,
    0x171d0b0311537b7d042939052304])

private theorem ok_Table2_c39_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2380000080018009a4a410a292d8288a0 9 t_Table2_c39_18 = true := by
  decide

private def t_Table2_c39_19 : NatCert :=
  (.leaf [
    0x32147a80044c405e18041b250f2b04813b1d6304170723050453417d4304,
    0x1139022226500329470b7b04])

private theorem ok_Table2_c39_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32c0000084009108b0a040a6c299288a0 9 t_Table2_c39_19 = true := by
  decide

private def t_Table2_c39_20 : NatCert :=
  (.leaf [0x4301730f2b25044c405e036347027a7c760339380256500803])

private theorem ok_Table2_c39_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14480008404110890300082000008100 8 t_Table2_c39_20 = true := by
  decide

private def t_Table2_c39_21 : NatCert :=
  (.leaf [0x5001404c5e031808023b7d0241230703475329037c76027a563803])

private theorem ok_Table2_c39_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34400000404910830900020801000180 8 t_Table2_c39_21 = true := by
  decide

private def t_Table2_c39_22 : NatCert :=
  (.leaf [
    0x41537d4304252b0f7304404c185e04565008033938027a7c7603,
    0x7b29470b0411072305041d3b816304])

private theorem ok_Table2_c39_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c4800084049108b0b000a28210289a0 9 t_Table2_c39_22 = true := by
  decide

private def t_Table2_c39_23 : NatCert :=
  .branch 27 t_Table2_c39_21 t_Table2_c39_22

private theorem ok_Table2_c39_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c4800084049108b0b000a28290289a0 9 t_Table2_c39_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23c4800084049108b0b000208010001a0)
    (m2 := 0x23c480008404910830900020801000180)
    (m3 := 0x23c400000404910830900020801000180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_21 ok_Table2_c39_22

private def t_Table2_c39_24 : NatCert :=
  .branch 23 t_Table2_c39_20 t_Table2_c39_23

private theorem ok_Table2_c39_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c4800084049108b0b000a28298289a0 9 t_Table2_c39_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23c4800084049108b0b00082000008100)
    (m2 := 0x23c480008404910890300082000008100)
    (m3 := 0x23c480008404110890300082000008100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_20 ok_Table2_c39_23

private def t_Table2_c39_25 : NatCert :=
  (.leaf [
    0x4729813b04110705230417180226083630047d534143040f252b7304,
    0x54444a03636202391d1b0b04])

private theorem ok_Table2_c39_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x22008000c0018049a0a410a68298289a0 9 t_Table2_c39_25 = true := by
  decide

private def t_Table2_c39_26 : NatCert :=
  (.leaf [0x4c185e03404102434402621402807c7603472902257302])

private theorem ok_Table2_c39_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104800044000109b0000022001100000 8 t_Table2_c39_26 = true := by
  decide

private def t_Table2_c39_27 : NatCert :=
  (.leaf [0x177b537d0447813b630405412307041b250f73047c5e024c7602181402, 0x1d29390b04])

private theorem ok_Table2_c39_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x238480008400810820a000228299088a0 8 t_Table2_c39_27 = true := by
  decide

private def t_Table2_c39_28 : NatCert :=
  (.leaf [0x2947052304410743031b250f73047c18405e04621402804c7603, 0x390b02177b537d041d813b6304])

private theorem ok_Table2_c39_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848000c4008108b0a000228299088a0 9 t_Table2_c39_28 = true := by
  decide

private def t_Table2_c39_29 : NatCert :=
  .branch 68 t_Table2_c39_27 t_Table2_c39_28

private theorem ok_Table2_c39_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848000c4008109b0a000228299088a0 9 t_Table2_c39_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848000c400810820a000228299088a0)
    (m2 := 0x338480008400810820a000228299088a0)
    (m3 := 0x238480008400810820a000228299088a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_27 ok_Table2_c39_28

private def t_Table2_c39_30 : NatCert :=
  .branch 17 t_Table2_c39_26 t_Table2_c39_29

private theorem ok_Table2_c39_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848000c4008109b0a000228299288a0 9 t_Table2_c39_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848000c4008109b0a00022001100000)
    (m2 := 0x33848000c4008109b0000022001100000)
    (m3 := 0x3384800044000109b0000022001100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_26 ok_Table2_c39_29

private def t_Table2_c39_31 : NatCert :=
  (.leaf [0x5e01404c4a032223021d073b03506e320339730f037c7602])

private theorem ok_Table2_c39_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10484000400114010a04000c20008080 8 t_Table2_c39_31 = true := by
  decide

private def t_Table2_c39_32 : NatCert :=
  (.leaf [0x5e0140224a03506e32032b73024c76022543027c7b020f0502])

private theorem ok_Table2_c39_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18484000400114090004082400008020 8 t_Table2_c39_32 = true := by
  decide

private def t_Table2_c39_33 : NatCert :=
  (.leaf [0x2b73024a01404c5e037d3b81037c76020f4302630b02506e3203])

private theorem ok_Table2_c39_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x230484008400114090804080000008800 8 t_Table2_c39_33 = true := by
  decide

private def t_Table2_c39_34 : NatCert :=
  (.leaf [0x473b638104074143030f252b73044a01224c405e046e5032037c7602, 0x11177d7b0429390b0504])

private theorem ok_Table2_c39_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2384840084001148b0a040a24008288a0 9 t_Table2_c39_34 = true := by
  decide

private def t_Table2_c39_35 : NatCert :=
  .branch 35 t_Table2_c39_33 t_Table2_c39_34

private theorem ok_Table2_c39_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2384840084001148b0a040a2c008288a0 9 t_Table2_c39_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2384840084001148b0a040800000088a0)
    (m2 := 0x238484008400114090804080000008800)
    (m3 := 0x230484008400114090804080000008800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_33 ok_Table2_c39_34

private def t_Table2_c39_36 : NatCert :=
  .branch 29 t_Table2_c39_32 t_Table2_c39_35

private theorem ok_Table2_c39_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2384840084001148b0a040a2c208288a0 9 t_Table2_c39_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2384840084001148b0a040824000080a0)
    (m2 := 0x238484008400114090004082400008020)
    (m3 := 0x238484000400114090004082400008020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_32 ok_Table2_c39_35

private def t_Table2_c39_37 : NatCert :=
  .branch 83 t_Table2_c39_31 t_Table2_c39_36

private theorem ok_Table2_c39_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2384840084009148b0a040a2c208288a0 9 t_Table2_c39_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x238484000400114010a040a2c208288a0)
    (m2 := 0x10484000400114010a04000c208288a0)
    (m3 := 0x10484000400114010a04000c20008080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_31 ok_Table2_c39_36

private def t_Table2_c39_38 : NatCert :=
  (.leaf [
    0x08261430044c365e1804222302807c7603390f1b73041d073b03,
    0x560e3238044462683e04504a6e4004])

private theorem ok_Table2_c39_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110484104404114114b45004c2910c180 9 t_Table2_c39_38 = true := by
  decide

private def t_Table2_c39_39 : NatCert :=
  (.leaf [0x320802142662032b73023b8102380e54037d4302252302807602])

private theorem ok_Table2_c39_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x320480004001000080904086800104100 8 t_Table2_c39_39 = true := by
  decide

private def t_Table2_c39_40 : NatCert :=
  (.leaf [0x29234705041b0f2b7304257d43036362022614320804380e5403807602, 0x171d3b07041181397b04])

private theorem ok_Table2_c39_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32848000c001000880b040a682892c1a0 9 t_Table2_c39_40 = true := by
  decide

private def t_Table2_c39_41 : NatCert :=
  .branch 11 t_Table2_c39_39 t_Table2_c39_40

private theorem ok_Table2_c39_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32848000c001000880b040a682892c9a0 9 t_Table2_c39_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32848000c001000880b040a6800104100)
    (m2 := 0x32848000c001000880904086800104100)
    (m3 := 0x328480004001000080904086800104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_39 ok_Table2_c39_40

private def t_Table2_c39_42 : NatCert :=
  (.leaf [0x390b051b04177b417d042981476304252b0f730423220214017601, 0x111d073b04])

private theorem ok_Table2_c39_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x228480008000000820a000a2c289288a0 8 t_Table2_c39_42 = true := by
  decide

private def t_Table2_c39_43 : NatCert :=
  (.leaf [0x23050741042981476304252b0f73047b7d7c035e220218140e034c307603, 0x17113b031d391b0b04])

private theorem ok_Table2_c39_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x238480008400010820a010a2c2992c8a0 9 t_Table2_c39_43 = true := by
  decide

private def t_Table2_c39_44 : NatCert :=
  .branch 54 t_Table2_c39_42 t_Table2_c39_43

private theorem ok_Table2_c39_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x238480008400010820a410a2c2992c8a0 9 t_Table2_c39_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x238480008400010820a000a2c2992c8a0)
    (m2 := 0x238480008000000820a000a2c289288a0)
    (m3 := 0x228480008000000820a000a2c289288a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_42 ok_Table2_c39_43

private def t_Table2_c39_45 : NatCert :=
  (.leaf [0x5662684c0414080e180454365e3004807c7603290147414303252b7303, 0x323e38220426504a6e04])

private theorem ok_Table2_c39_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104841044051148a41450a6401104100 9 t_Table2_c39_45 = true := by
  decide

private def t_Table2_c39_46 : NatCert :=
  (.leaf [0x5032223e044a08686e0454363026040f252b0339736303807c7603434702, 0x5e624c0356380e1404])

private theorem ok_Table2_c39_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11048410c40511488434508640010c100 9 t_Table2_c39_46 = true := by
  decide

private def t_Table2_c39_47 : NatCert :=
  (.leaf [0x1d3b638104304c5e03391b0b050407414303257d2b7304807c7603, 0x47297b230422260262683e03])

private theorem ok_Table2_c39_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848010c4000108a4a010a6c280008a0 9 t_Table2_c39_47 = true := by
  decide

private def t_Table2_c39_48 : NatCert :=
  (.leaf [0x08684a6e045014623e045e543618047d01807c76032507022b414703, 0x4c56220326323003])

private theorem ok_Table2_c39_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130404104405114824045086401100180 9 t_Table2_c39_48 = true := by
  decide

private def t_Table2_c39_49 : NatCert :=
  (.leaf [0x56013e011d633b81044c5e180341072305041b0f43037d2b7303807c7603, 0x47297b0b04])

private theorem ok_Table2_c39_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3384800084040108a48000a08290088a0 9 t_Table2_c39_49 = true := by
  decide

private def t_Table2_c39_50 : NatCert :=
  (.leaf [0x4741237b04224a6803083002545e361804070b05031b0f4303257d2b7304, 0x500129631d3b04])

private theorem ok_Table2_c39_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x280801084011048a08410a2c290089a0 9 t_Table2_c39_50 = true := by
  decide

private def t_Table2_c39_51 : NatCert :=
  (.leaf [
    0x1d633b81045e5436180441072305044a68086e041b0f4303257d2b7304,
    0x47297b0b0450322256046214383e04])

private theorem ok_Table2_c39_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x22808410c4051048a49440a2c291089a0 9 t_Table2_c39_51 = true := by
  decide

private def t_Table2_c39_52 : NatCert :=
  (.leaf [
    0x5e4c300341072305044a08686e045436187c041b0f4303257d2b7304,
    0x47297b0b0432225056046214383e041d633b8104])

private theorem ok_Table2_c39_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23808410c4051148a49450a2c291089a0 10 t_Table2_c39_52 = true := by
  decide

private def t_Table2_c39_53 : NatCert :=
  .branch 118 t_Table2_c39_51 t_Table2_c39_52

private theorem ok_Table2_c39_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23848410c4051148a49450a2c291089a0 10 t_Table2_c39_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22808410c4051148a49450a2c291089a0)
    (m2 := 0x22808410c4051048a49450a2c291089a0)
    (m3 := 0x22808410c4051048a49440a2c291089a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_51 ok_Table2_c39_52

private def t_Table2_c39_54 : NatCert :=
  .branch 128 t_Table2_c39_50 t_Table2_c39_53

private theorem ok_Table2_c39_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a49450a2c291089a0 10 t_Table2_c39_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2808010c4051148a49450a2c291089a0)
    (m2 := 0x280801084011048a49450a2c291089a0)
    (m3 := 0x280801084011048a08410a2c291089a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_50 ok_Table2_c39_53

private def t_Table2_c39_55 : NatCert :=
  .branch 38 t_Table2_c39_49 t_Table2_c39_54

private theorem ok_Table2_c39_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a49450a6c291089a0 10 t_Table2_c39_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4051148a48000a08290089a0)
    (m2 := 0x33848410c4040108a48000a08290088a0)
    (m3 := 0x3384800084040108a48000a08290088a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_49 ok_Table2_c39_54

private def t_Table2_c39_56 : NatCert :=
  .branch 57 t_Table2_c39_48 t_Table2_c39_55

private theorem ok_Table2_c39_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a4b450a6c291089a0 10 t_Table2_c39_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c405114824045086c291089a0)
    (m2 := 0x338484104405114824045086401100180)
    (m3 := 0x130404104405114824045086401100180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_48 ok_Table2_c39_55

private def t_Table2_c39_57 : NatCert :=
  .branch 14 t_Table2_c39_47 t_Table2_c39_56

private theorem ok_Table2_c39_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a4b450a6c2910c9a0 10 t_Table2_c39_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4051148a4b450a6c280008a0)
    (m2 := 0x33848410c4051148a4a010a6c280008a0)
    (m3 := 0x33848410c4000108a4a010a6c280008a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_47 ok_Table2_c39_56

private def t_Table2_c39_58 : NatCert :=
  .branch 23 t_Table2_c39_46 t_Table2_c39_57

private theorem ok_Table2_c39_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a4b450a6c2990c9a0 10 t_Table2_c39_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4051148a4b4508640010c100)
    (m2 := 0x33848410c40511488434508640010c100)
    (m3 := 0x33848410c40511488434508640010c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_46 ok_Table2_c39_57

private def t_Table2_c39_59 : NatCert :=
  .branch 17 t_Table2_c39_45 t_Table2_c39_58

private theorem ok_Table2_c39_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051148a4b450a6c2992c9a0 10 t_Table2_c39_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4051148a4b450a6401104100)
    (m2 := 0x33848410c4051148a41450a6401104100)
    (m3 := 0x3384841044051148a41450a6401104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_45 ok_Table2_c39_58

private def t_Table2_c39_60 : NatCert :=
  .branch 68 t_Table2_c39_44 t_Table2_c39_59

private theorem ok_Table2_c39_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051149a4b450a6c2992c9a0 10 t_Table2_c39_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c400010820a410a6c2992c9a0)
    (m2 := 0x338480008400010820a410a2c2992c9a0)
    (m3 := 0x238480008400010820a410a2c2992c8a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_44 ok_Table2_c39_59

private def t_Table2_c39_61 : NatCert :=
  .branch 64 t_Table2_c39_41 t_Table2_c39_60

private theorem ok_Table2_c39_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4051149b4b450a6c2992c9a0 10 t_Table2_c39_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c405000880b040a6c2992c9a0)
    (m2 := 0x33848000c001000880b040a682892c9a0)
    (m3 := 0x32848000c001000880b040a682892c9a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_41 ok_Table2_c39_60

private def t_Table2_c39_62 : NatCert :=
  .branch 83 t_Table2_c39_38 t_Table2_c39_61

private theorem ok_Table2_c39_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4059149b4b450a6c2992c9a0 10 t_Table2_c39_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x338484104404114114b450a6c2992c9a0)
    (m2 := 0x110484104404114114b45004c2992c9a0)
    (m3 := 0x110484104404114114b45004c2910c180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_38 ok_Table2_c39_61

private def t_Table2_c39_63 : NatCert :=
  .branch 26 t_Table2_c39_37 t_Table2_c39_62

private theorem ok_Table2_c39_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4059149b4b450a6c2d92c9a0 10 t_Table2_c39_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4059149b4b450a2c208288a0)
    (m2 := 0x33848410c4059148b0a040a2c208288a0)
    (m3 := 0x3384840084009148b0a040a2c208288a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_37 ok_Table2_c39_62

private def t_Table2_c39_64 : NatCert :=
  .branch 44 t_Table2_c39_30 t_Table2_c39_63

private theorem ok_Table2_c39_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33848410c4059149b4b451a6c2d92c9a0 10 t_Table2_c39_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33848410c4059149b0a0002282992c9a0)
    (m2 := 0x33848410c4008109b0a000228299288a0)
    (m3 := 0x33848000c4008109b0a000228299288a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_30 ok_Table2_c39_63

private def t_Table2_c39_65 : NatCert :=
  .branch 122 t_Table2_c39_25 t_Table2_c39_64

private theorem ok_Table2_c39_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c48410c4059149b4b451a6c2d92c9a0 10 t_Table2_c39_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22008000c4059149b4b451a6c2d92c9a0)
    (m2 := 0x22008000c0018049b4b451a6c2d92c9a0)
    (m3 := 0x22008000c0018049a0a410a682d92c9a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_25 ok_Table2_c39_64

private def t_Table2_c39_66 : NatCert :=
  .branch 32 t_Table2_c39_24 t_Table2_c39_65

private theorem ok_Table2_c39_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c48410c4059149b4b451a6d2d92c9a0 10 t_Table2_c39_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c48410c4059149b4b400a28298289a0)
    (m2 := 0x33c48410c4049108b0b000a28298289a0)
    (m3 := 0x33c4800084049108b0b000a28298289a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_24 ok_Table2_c39_65

private def t_Table2_c39_67 : NatCert :=
  .branch 114 t_Table2_c39_19 t_Table2_c39_66

private theorem ok_Table2_c39_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c4c410c4059149b4b451a6d2d92c9a0 10 t_Table2_c39_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32c0000084059149b4b451a6d2d92c9a0)
    (m2 := 0x32c0000084009108b0b451a6d2d92c9a0)
    (m3 := 0x32c0000084009108b0a040a6c2992c9a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_19 ok_Table2_c39_66

private def t_Table2_c39_68 : NatCert :=
  .branch 116 t_Table2_c39_18 t_Table2_c39_67

private theorem ok_Table2_c39_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c5c410c4059149b4b451a6d2d92c9a0 10 t_Table2_c39_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2380000084059149b4b451a6d2d92c9a0)
    (m2 := 0x2380000080018009a4b451a6d2d92c9a0)
    (m3 := 0x2380000080018009a4a410a292d92c9a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_18 ok_Table2_c39_67

private def t_Table2_c39_69 : NatCert :=
  .branch 120 t_Table2_c39_17 t_Table2_c39_68

private theorem ok_Table2_c39_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d5c410c4059149b4b451a6d2d92c9a0 10 t_Table2_c39_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32808000c4059149b4b451a6d2d92c9a0)
    (m2 := 0x3280800084048108b4b451a6d2d92c9a0)
    (m3 := 0x3280800084048108b0b001a2c2d92c9a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_17 ok_Table2_c39_68

private def t_Table2_c39_70 : NatCert :=
  .branch 47 t_Table2_c39_16 t_Table2_c39_69

private theorem ok_Table2_c39_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d5c410c4059149b4b459a6d2d92c9a0 10 t_Table2_c39_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33d5c410c40591499414410450d92c9a0)
    (m2 := 0x33d5c410440511499414410450d90c100)
    (m3 := 0x11d5c410440511499414410450d90c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c39_16 ok_Table2_c39_69

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_39`. -/
theorem Table2_132_chunk_39 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d5c410c4059149b4b459a6d2d92c9a0 10 c = true :=
  ⟨t_Table2_c39_70, ok_Table2_c39_70⟩

end ForbiddenDifferences
