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
# Branch-and-Bound Certificates for Table2 (Part 3)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c6_0 : NatCert :=
  (.leaf [0x45556103651d025c016244020d3502405e1803])

private theorem ok_Table2_c6_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26502000310020000021002000 6 t_Table2_c6_0 = true := by
  decide

private def t_Table2_c6_1 : NatCert :=
  (.leaf [0x0d0f090304556167650433173f350440185e03454402625c1403, 0x39271b1d04])

private theorem ok_Table2_c6_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa650200031822800802990a208 7 t_Table2_c6_1 = true := by
  decide

private def t_Table2_c6_2 : NatCert :=
  .branch 21 t_Table2_c6_0 t_Table2_c6_1

private theorem ok_Table2_c6_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6502000318228008029b0a208 7 t_Table2_c6_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6502000318228000021002000)
    (m2 := 0xa6502000310020000021002000)
    (m3 := 0x26502000310020000021002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_0 ok_Table2_c6_1

private def t_Table2_c6_3 : NatCert :=
  (.leaf [0x18010f0136305e036765020d35020e085603])

private theorem ok_Table2_c6_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa040400000006100000100e100 6 t_Table2_c6_3 = true := by
  decide

private def t_Table2_c6_4 : NatCert :=
  (.leaf [0x1801453502260136305e03171d6503085602])

private theorem ok_Table2_c6_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20404000200061004021800100 6 t_Table2_c6_4 = true := by
  decide

private def t_Table2_c6_5 : NatCert :=
  (.leaf [0x09150235010e01185e02360830260433171d03])

private theorem ok_Table2_c6_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400000000069004021a04300 6 t_Table2_c6_5 = true := by
  decide

private def t_Table2_c6_6 : NatCert :=
  (.leaf [0x672b0315043339453504171d0d6504185e020e56020836302604, 0x1b09612d04])

private theorem ok_Table2_c6_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2404000200269284029a06308 7 t_Table2_c6_6 = true := by
  decide

private def t_Table2_c6_7 : NatCert :=
  .branch 85 t_Table2_c6_5 t_Table2_c6_6

private theorem ok_Table2_c6_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2406000200269284029a06308 7 t_Table2_c6_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x400000000269284029a06308)
    (m2 := 0x400000000069004029a06308)
    (m3 := 0x400000000069004021a04300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_5 ok_Table2_c6_6

private def t_Table2_c6_8 : NatCert :=
  .branch 15 t_Table2_c6_4 t_Table2_c6_7

private theorem ok_Table2_c6_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2406000200269284029a0e308 7 t_Table2_c6_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2406000200269284021800100)
    (m2 := 0xa2406000200061004021800100)
    (m3 := 0x20404000200061004021800100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_4 ok_Table2_c6_7

private def t_Table2_c6_9 : NatCert :=
  .branch 39 t_Table2_c6_3 t_Table2_c6_8

private theorem ok_Table2_c6_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240600020026928c029a0e308 7 t_Table2_c6_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa240600020006100000100e308)
    (m2 := 0xa240400000006100000100e100)
    (m3 := 0xa040400000006100000100e100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_3 ok_Table2_c6_8

private def t_Table2_c6_10 : NatCert :=
  (.leaf [0x18405e035c0e02350115090233171d03])

private theorem ok_Table2_c6_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x500000010028000021a04200 6 t_Table2_c6_10 = true := by
  decide

private def t_Table2_c6_11 : NatCert :=
  (.leaf [0x225e02363502404a4403171d02330902])

private theorem ok_Table2_c6_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x400004110068000420800200 6 t_Table2_c6_11 = true := by
  decide

private def t_Table2_c6_12 : NatCert :=
  (.leaf [0x1801350115090236300233171d03084402])

private theorem ok_Table2_c6_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x100069000021a00300 6 t_Table2_c6_12 = true := by
  decide

private def t_Table2_c6_13 : NatCert :=
  (.leaf [0x504a080e04185e40220432205a30041a3844620436350215090233171d03])

private theorem ok_Table2_c6_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x444010411016d000525a04300 7 t_Table2_c6_13 = true := by
  decide

private def t_Table2_c6_14 : NatCert :=
  .branch 92 t_Table2_c6_12 t_Table2_c6_13

private theorem ok_Table2_c6_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x454010411016d000525a04300 7 t_Table2_c6_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11016d000525a04300)
    (m2 := 0x100069000525a04300)
    (m3 := 0x100069000021a00300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_12 ok_Table2_c6_13

private def t_Table2_c6_15 : NatCert :=
  .branch 20 t_Table2_c6_11 t_Table2_c6_14

private theorem ok_Table2_c6_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x454010411016d000525b04300 7 t_Table2_c6_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x454010411016d000420800200)
    (m2 := 0x4540104110068000420800200)
    (m3 := 0x400004110068000420800200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_11 ok_Table2_c6_14

private def t_Table2_c6_16 : NatCert :=
  .branch 38 t_Table2_c6_10 t_Table2_c6_15

private theorem ok_Table2_c6_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x454010411016d004525b04300 7 t_Table2_c6_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4540104110028000021a04300)
    (m2 := 0x4500000010028000021a04200)
    (m3 := 0x500000010028000021a04200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_10 ok_Table2_c6_15

private def t_Table2_c6_17 : NatCert :=
  (.leaf [0x5c560e030f09611b04152b67030418405e03453f333504170d1d6504, 0x392d02])

private theorem ok_Table2_c6_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2504000218228280029a0e208 7 t_Table2_c6_17 = true := by
  decide

private def t_Table2_c6_18 : NatCert :=
  (.leaf [0x152b0367041b0f61090439453f3504171d0d6504185e0236302003, 0x332d2703])

private theorem ok_Table2_c6_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2400000208269288129a0a208 7 t_Table2_c6_18 = true := by
  decide

private def t_Table2_c6_19 : NatCert :=
  (.leaf [0x0e013335020d0302676502224002386202])

private theorem ok_Table2_c6_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4000000010128000400006008 6 t_Table2_c6_19 = true := by
  decide

private def t_Table2_c6_20 : NatCert :=
  (.leaf [0x2201405e30034462023335026501670302])

private theorem ok_Table2_c6_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4400000110029000400000008 6 t_Table2_c6_20 = true := by
  decide

private def t_Table2_c6_21 : NatCert :=
  (.leaf [0x3020025e18023533020d0302676502363802])

private theorem ok_Table2_c6_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0400000000169000101002008 6 t_Table2_c6_21 = true := by
  decide

private def t_Table2_c6_22 : NatCert :=
  (.leaf [0x5438444a043608323004225e401804145c2062043335020d0302676502])

private theorem ok_Table2_c6_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa450100411016d000501102108 7 t_Table2_c6_22 = true := by
  decide

private def t_Table2_c6_23 : NatCert :=
  .branch 80 t_Table2_c6_21 t_Table2_c6_22

private theorem ok_Table2_c6_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa450110411016d000501102108 7 t_Table2_c6_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa040000000016d000501102108)
    (m2 := 0xa0400000000169000101102108)
    (m3 := 0xa0400000000169000101002008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_21 ok_Table2_c6_22

private def t_Table2_c6_24 : NatCert :=
  .branch 14 t_Table2_c6_20 t_Table2_c6_23

private theorem ok_Table2_c6_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa450110411016d000501106108 7 t_Table2_c6_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa450110411016d000400000008)
    (m2 := 0xa4501104110029000400000008)
    (m3 := 0xa4400000110029000400000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_20 ok_Table2_c6_23

private def t_Table2_c6_25 : NatCert :=
  .branch 90 t_Table2_c6_19 t_Table2_c6_24

private theorem ok_Table2_c6_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa454110411016d000501106108 7 t_Table2_c6_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa400000011016d000501106108)
    (m2 := 0xa4000000010128000501106108)
    (m3 := 0xa4000000010128000400006008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_19 ok_Table2_c6_24

private def t_Table2_c6_26 : NatCert :=
  (.leaf [0x145c0e0336543020044462381a045a08504a0403014022185e042b0d6503])

private theorem ok_Table2_c6_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24541104110141080505106108 7 t_Table2_c6_26 = true := by
  decide

private def t_Table2_c6_27 : NatCert :=
  (.leaf [0x0f032b67042d2761090445393f35040d171d65044a4402543602405e2203])

private theorem ok_Table2_c6_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240100431826028842080a208 7 t_Table2_c6_27 = true := by
  decide

private def t_Table2_c6_28 : NatCert :=
  (.leaf [0x44014a2202505c62032701453f02171d6503])

private theorem ok_Table2_c6_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24100104308000008420800000 6 t_Table2_c6_28 = true := by
  decide

private def t_Table2_c6_29 : NatCert :=
  (.leaf [0x3f350245270240185e03500802171d65033801])

private theorem ok_Table2_c6_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20400100218120008021800100 6 t_Table2_c6_29 = true := by
  decide

private def t_Table2_c6_30 : NatCert :=
  (.leaf [0x4450544a0440225e18045a320830045c1a3862043f3502452702171d6503])

private theorem ok_Table2_c6_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24541104318125008425800100 7 t_Table2_c6_30 = true := by
  decide

private def t_Table2_c6_31 : NatCert :=
  .branch 32 t_Table2_c6_29 t_Table2_c6_30

private theorem ok_Table2_c6_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24541104318125008525800100 7 t_Table2_c6_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24541104318120008021800100)
    (m2 := 0x24540100218120008021800100)
    (m3 := 0x20400100218120008021800100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_29 ok_Table2_c6_30

private def t_Table2_c6_32 : NatCert :=
  .branch 54 t_Table2_c6_28 t_Table2_c6_31

private theorem ok_Table2_c6_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24541104318165008525800100 7 t_Table2_c6_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24541104308000008525800100)
    (m2 := 0x24100104308000008420800000)
    (m3 := 0x24100104308000008420800000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_28 ok_Table2_c6_31

private def t_Table2_c6_33 : NatCert :=
  (.leaf [0x610145171d032d67393f0427031509042b0d6503624402504a5c2204])

private theorem ok_Table2_c6_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6100104308200288420a02208 7 t_Table2_c6_33 = true := by
  decide

private def t_Table2_c6_34 : NatCert :=
  (.leaf [0x44012709612d045418020830022b67031504170d1d6504453f393504])

private theorem ok_Table2_c6_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2001000308221288021a02308 7 t_Table2_c6_34 = true := by
  decide

private def t_Table2_c6_35 : NatCert :=
  (.leaf [0x38540227612d0367032b15045e402203206202393f453504171d0d6504])

private theorem ok_Table2_c6_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6401000218320288520a02008 7 t_Table2_c6_35 = true := by
  decide

private def t_Table2_c6_36 : NatCert :=
  (.leaf [
    0x2d6127090420325a3004185e402204381a446204393f453504170d1d6504,
    0x2b0315670454504a0e04])

private theorem ok_Table2_c6_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6441104318325288525a06208 8 t_Table2_c6_36 = true := by
  decide

private def t_Table2_c6_37 : NatCert :=
  .branch 8 t_Table2_c6_35 t_Table2_c6_36

private theorem ok_Table2_c6_37 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6441104318325288525a06308 8 t_Table2_c6_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6441104318325288520a02008)
    (m2 := 0xa6441104318320288520a02008)
    (m3 := 0xa6401000218320288520a02008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_35 ok_Table2_c6_36

private def t_Table2_c6_38 : NatCert :=
  .branch 92 t_Table2_c6_34 t_Table2_c6_37

private theorem ok_Table2_c6_38 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6541104318325288525a06308 8 t_Table2_c6_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2001000318325288525a06308)
    (m2 := 0xa2001000308221288525a06308)
    (m3 := 0xa2001000308221288021a02308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_34 ok_Table2_c6_37

private def t_Table2_c6_39 : NatCert :=
  .branch 54 t_Table2_c6_33 t_Table2_c6_38

private theorem ok_Table2_c6_39 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6541104318365288525a06308 8 t_Table2_c6_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6541104308200288525a06308)
    (m2 := 0xa6100104308200288420a02208)
    (m3 := 0xa6100104308200288420a02208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_33 ok_Table2_c6_38

private def t_Table2_c6_40 : NatCert :=
  .branch 15 t_Table2_c6_32 t_Table2_c6_39

private theorem ok_Table2_c6_40 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6541104318365288525a0e308 8 t_Table2_c6_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6541104318365288525800100)
    (m2 := 0xa6541104318165008525800100)
    (m3 := 0x24541104318165008525800100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_32 ok_Table2_c6_39

private def t_Table2_c6_41 : NatCert :=
  .branch 20 t_Table2_c6_27 t_Table2_c6_40

private theorem ok_Table2_c6_41 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6541104318365288525b0e308 8 t_Table2_c6_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa654110431836528842080a208)
    (m2 := 0xa654110431826028842080a208)
    (m3 := 0xa240100431826028842080a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_27 ok_Table2_c6_40

private def t_Table2_c6_42 : NatCert :=
  .branch 51 t_Table2_c6_26 t_Table2_c6_41

private theorem ok_Table2_c6_42 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654110431836d288525b0e308 8 t_Table2_c6_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6541104110141080525b0e308)
    (m2 := 0x24541104110141080505106108)
    (m3 := 0x24541104110141080505106108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_26 ok_Table2_c6_41

private def t_Table2_c6_43 : NatCert :=
  .branch 27 t_Table2_c6_25 t_Table2_c6_42

private theorem ok_Table2_c6_43 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654110431836d28852db0e308 8 t_Table2_c6_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa654110431836d000501106108)
    (m2 := 0xa654110411016d000501106108)
    (m3 := 0xa454110411016d000501106108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_25 ok_Table2_c6_42

private def t_Table2_c6_44 : NatCert :=
  .branch 86 t_Table2_c6_18 t_Table2_c6_43

private theorem ok_Table2_c6_44 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654510431836d28852db0e308 8 t_Table2_c6_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa240000021836d28852db0e308)
    (m2 := 0xa240000020826928812db0e308)
    (m3 := 0xa2400000208269288129a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_18 ok_Table2_c6_43

private def t_Table2_c6_45 : NatCert :=
  .branch 38 t_Table2_c6_17 t_Table2_c6_44

private theorem ok_Table2_c6_45 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654510431836d28c52db0e308 8 t_Table2_c6_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6545104318228280029a0e308)
    (m2 := 0xa6504000218228280029a0e208)
    (m3 := 0xa2504000218228280029a0e208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_17 ok_Table2_c6_44

private def t_Table2_c6_46 : NatCert :=
  .branch 85 t_Table2_c6_16 t_Table2_c6_45

private theorem ok_Table2_c6_46 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654710431836d28c52db0e308 8 t_Table2_c6_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x454010411836d28c52db0e308)
    (m2 := 0x454010411016d00452db0e308)
    (m3 := 0x454010411016d004525b04300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_16 ok_Table2_c6_45

private def t_Table2_c6_47 : NatCert :=
  .branch 62 t_Table2_c6_9 t_Table2_c6_46

private theorem ok_Table2_c6_47 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654710431c36d28c52db0e308 8 t_Table2_c6_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa654700020026928c52db0e308)
    (m2 := 0xa240600020026928c029a0e308)
    (m3 := 0xa240600020026928c029a0e308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_9 ok_Table2_c6_46

private def t_Table2_c6_48 : NatCert :=
  .branch 44 t_Table2_c6_2 t_Table2_c6_47

private theorem ok_Table2_c6_48 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654710431c36d38c52db0e308 8 t_Table2_c6_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6547104318228008029b0e308)
    (m2 := 0xa6502000318228008029b0a208)
    (m3 := 0xa6502000318228008029b0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c6_2 ok_Table2_c6_47

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_6`. -/
theorem Table2_104_chunk_6 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654710431c36d38c52db0e308 8 c = true :=
  ⟨t_Table2_c6_48, ok_Table2_c6_48⟩

private def t_Table2_c7_0 : NatCert :=
  (.leaf [0x114b57050445630b27043f332d49043b593165045d5e0239380230362003])

private theorem ok_Table2_c7_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2862800a208b4b208100020820 7 t_Table2_c7_0 = true := by
  decide

private def t_Table2_c7_1 : NatCert :=
  (.leaf [0x455163570439110b05043f334f49043b59316504302c36540426084403, 0x4b2d2703])

private theorem ok_Table2_c7_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2802928a308a4b30c000020920 7 t_Table2_c7_1 = true := by
  decide

private def t_Table2_c7_2 : NatCert :=
  (.leaf [0x33013911272d044557513b043f0b055d04314f59650432303603])

private theorem ok_Table2_c7_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20228280208a4f208000020820 6 t_Table2_c7_2 = true := by
  decide

private def t_Table2_c7_3 : NatCert :=
  (.leaf [0x335d0239630b27043f45513b045711052d04314f596504365e0230321403])

private theorem ok_Table2_c7_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x28628280208a4f208000120820 7 t_Table2_c7_3 = true := by
  decide

private def t_Table2_c7_4 : NatCert :=
  .branch 98 t_Table2_c7_2 t_Table2_c7_3

private theorem ok_Table2_c7_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c628280208a4f208000120820 7 t_Table2_c7_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20228280208a4f208000120820)
    (m2 := 0x20228280208a4f208000120820)
    (m3 := 0x20228280208a4f208000020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_2 ok_Table2_c7_3

private def t_Table2_c7_5 : NatCert :=
  (.leaf [0x362054300438623e44045614080e04225e404c04635965033b114b03, 0x5a2c2603])

private theorem ok_Table2_c7_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c465018114941104500124100 7 t_Table2_c7_5 = true := by
  decide

private def t_Table2_c7_6 : NatCert :=
  (.leaf [0x5436263004383e6244044b452751043f392d05040814560e0440225e4c04, 0x20322c03])

private theorem ok_Table2_c7_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x440521831c34530c500104120 7 t_Table2_c7_6 = true := by
  decide

private def t_Table2_c7_7 : NatCert :=
  (.leaf [0x325a30032c2636540420443e62045614080e04225e404c043165025101])

private theorem ok_Table2_c7_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24445210114047104500104100 7 t_Table2_c7_7 = true := by
  decide

private def t_Table2_c7_8 : NatCert :=
  (.leaf [0x63620254014b512d27041145573b043f0b5d05045e404c034f654903])

private theorem ok_Table2_c7_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60929a218800208000020820 7 t_Table2_c7_8 = true := by
  decide

private def t_Table2_c7_9 : NatCert :=
  (.leaf [0x3f45494f04510b5d63044b052d11043b65310327260230365e03203e02])

private theorem ok_Table2_c7_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2860028a20c84320c100020820 7 t_Table2_c7_9 = true := by
  decide

private def t_Table2_c7_10 : NatCert :=
  (.leaf [0x3f3e022d0511570463515d0b040e01405e4c034b454f49043b653103])

private theorem ok_Table2_c7_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2860829a21c802200000024820 7 t_Table2_c7_10 = true := by
  decide

private def t_Table2_c7_11 : NatCert :=
  (.leaf [0x570511035d63510b04365e4c032c22024b3f49030e1402])

private theorem ok_Table2_c7_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x860821a008040100400124820 6 t_Table2_c7_11 = true := by
  decide

private def t_Table2_c7_12 : NatCert :=
  (.leaf [0x514b272d041163573b043f055d0b042c303603654f49035e4c22030e1402])

private theorem ok_Table2_c7_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2860829a008841308400124820 7 t_Table2_c7_12 = true := by
  decide

private def t_Table2_c7_13 : NatCert :=
  .branch 49 t_Table2_c7_11 t_Table2_c7_12

private theorem ok_Table2_c7_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2860829a008843308400124820 7 t_Table2_c7_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2860829a008040100400124820)
    (m2 := 0x860821a008040100400124820)
    (m3 := 0x860821a008040100400124820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_11 ok_Table2_c7_12

private def t_Table2_c7_14 : NatCert :=
  (.leaf [0x30205a5404362c0e0804381462035e4c220327013165025701])

private theorem ok_Table2_c7_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24449010000143108500104100 7 t_Table2_c7_14 = true := by
  decide

private def t_Table2_c7_15 : NatCert :=
  (.leaf [0x30205a5404143e3862045e224c4004362c0e08045d0502573b02654902])

private theorem ok_Table2_c7_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24649012014941100500104120 7 t_Table2_c7_15 = true := by
  decide

private def t_Table2_c7_16 : NatCert :=
  (.leaf [0x572d110504143e3862045e4c2240042c360e0804653b31034b454f4904, 0x630b5d510430205a5404])

private theorem ok_Table2_c7_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64929a214943300500124920 8 t_Table2_c7_16 = true := by
  decide

private def t_Table2_c7_17 : NatCert :=
  .branch 39 t_Table2_c7_15 t_Table2_c7_16

private theorem ok_Table2_c7_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64929a214943308500124920 8 t_Table2_c7_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64929a214941100500124920)
    (m2 := 0x2c649012014941100500104120)
    (m3 := 0x24649012014941100500104120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_15 ok_Table2_c7_16

private def t_Table2_c7_18 : NatCert :=
  .branch 63 t_Table2_c7_14 t_Table2_c7_17

private theorem ok_Table2_c7_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64929a21c943308500124920 8 t_Table2_c7_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c649010000143108500124920)
    (m2 := 0x24449010000143108500104120)
    (m3 := 0x24449010000143108500104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_14 ok_Table2_c7_17

private def t_Table2_c7_19 : NatCert :=
  .branch 68 t_Table2_c7_13 t_Table2_c7_18

private theorem ok_Table2_c7_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64929a31c943308500124920 8 t_Table2_c7_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64829a008843308500124920)
    (m2 := 0x2860829a008843308400124920)
    (m3 := 0x2860829a008843308400124820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_13 ok_Table2_c7_18

private def t_Table2_c7_20 : NatCert :=
  .branch 38 t_Table2_c7_10 t_Table2_c7_19

private theorem ok_Table2_c7_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64929a31c94330c500124920 8 t_Table2_c7_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64929a31c802200000024920)
    (m2 := 0x2c60829a21c802200000024820)
    (m3 := 0x2860829a21c802200000024820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_10 ok_Table2_c7_19

private def t_Table2_c7_21 : NatCert :=
  .branch 86 t_Table2_c7_9 t_Table2_c7_20

private theorem ok_Table2_c7_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64d29a31c94330c500124920 8 t_Table2_c7_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2860028a21c94330c500124920)
    (m2 := 0x2860028a20c84320c100124920)
    (m3 := 0x2860028a20c84320c100020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_9 ok_Table2_c7_20

private def t_Table2_c7_22 : NatCert :=
  .branch 50 t_Table2_c7_8 t_Table2_c7_21

private theorem ok_Table2_c7_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64d29a31c94730c500124920 8 t_Table2_c7_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64d29a218800208000124920)
    (m2 := 0x2c60929a218800208000020820)
    (m3 := 0x2c60929a218800208000020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_8 ok_Table2_c7_21

private def t_Table2_c7_23 : NatCert :=
  .branch 57 t_Table2_c7_7 t_Table2_c7_22

private theorem ok_Table2_c7_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64d29a31cb4730c500124920 8 t_Table2_c7_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64d290114047104500124920)
    (m2 := 0x24445210114047104500104100)
    (m3 := 0x24445210114047104500104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_7 ok_Table2_c7_22

private def t_Table2_c7_24 : NatCert :=
  .branch 89 t_Table2_c7_6 t_Table2_c7_23

private theorem ok_Table2_c7_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c66d29a31cb4730c500124920 8 t_Table2_c7_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x440521831cb4730c500124920)
    (m2 := 0x440521831c34530c500124920)
    (m3 := 0x440521831c34530c500104120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_6 ok_Table2_c7_23

private def t_Table2_c7_25 : NatCert :=
  .branch 51 t_Table2_c7_5 t_Table2_c7_24

private theorem ok_Table2_c7_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c66d29a31cb4f30c500124920 8 t_Table2_c7_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c66d29a114941104500124920)
    (m2 := 0x2c465018114941104500124100)
    (m3 := 0x2c465018114941104500124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_5 ok_Table2_c7_24

private def t_Table2_c7_26 : NatCert :=
  .branch 74 t_Table2_c7_4 t_Table2_c7_25

private theorem ok_Table2_c7_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c66d29e31cb4f30c500124920 8 t_Table2_c7_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c628280208a4f30c500124920)
    (m2 := 0x2c628280208a4f208000124920)
    (m3 := 0x2c628280208a4f208000120820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_4 ok_Table2_c7_25

private def t_Table2_c7_27 : NatCert :=
  .branch 92 t_Table2_c7_1 t_Table2_c7_26

private theorem ok_Table2_c7_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c76d29e31cb4f30c500124920 8 t_Table2_c7_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2802928a31cb4f30c500124920)
    (m2 := 0x2802928a308a4b30c500124920)
    (m3 := 0x2802928a308a4b30c000020920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_1 ok_Table2_c7_26

private def t_Table2_c7_28 : NatCert :=
  .branch 80 t_Table2_c7_0 t_Table2_c7_27

private theorem ok_Table2_c7_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c76d39e31cb4f30c500124920 8 t_Table2_c7_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2862800a208b4f30c500124920)
    (m2 := 0x2862800a208b4b208100124920)
    (m3 := 0x2862800a208b4b208100020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c7_0 ok_Table2_c7_27

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_7`. -/
theorem Table2_104_chunk_7 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c76d39e31cb4f30c500124920 8 c = true :=
  ⟨t_Table2_c7_28, ok_Table2_c7_28⟩

private def t_Table2_c8_0 : NatCert :=
  (.leaf [0x2933020b63110315091f035e4c02180e025c3e02])

private theorem ok_Table2_c8_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8500010004008020081224a00 6 t_Table2_c8_0 = true := by
  decide

private def t_Table2_c8_1 : NatCert :=
  (.leaf [0x4c5e405c043e3d0211633b1d0409150533041f234735040b29175d04, 0x0e1802])

private theorem ok_Table2_c8_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x87000108168280208a1a24a20 7 t_Table2_c8_1 = true := by
  decide

private def t_Table2_c8_2 : NatCert :=
  .branch 65 t_Table2_c8_0 t_Table2_c8_1

private theorem ok_Table2_c8_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x87000108368280208a1a24a20 7 t_Table2_c8_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x87000100040080208a1a24a20)
    (m2 := 0x8500010004008020081224a20)
    (m3 := 0x8500010004008020081224a00) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_0 ok_Table2_c8_1

private def t_Table2_c8_3 : NatCert :=
  (.leaf [0x235d053304350b116304471d3b4104151f2509045e304c033618080e04, 0x291702])

private theorem ok_Table2_c8_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x86000108208690228a1a24b20 7 t_Table2_c8_3 = true := by
  decide

private def t_Table2_c8_4 : NatCert :=
  (.leaf [0x200e02322c085a04141a386204093d02151102])

private theorem ok_Table2_c8_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4040000002104100104324300 6 t_Table2_c8_4 = true := by
  decide

private def t_Table2_c8_5 : NatCert :=
  (.leaf [0x200e02141a386204322c085a043d014763021f092503])

private theorem ok_Table2_c8_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc040000802104102184104300 6 t_Table2_c8_5 = true := by
  decide

private def t_Table2_c8_6 : NatCert :=
  (.leaf [0x0b631d1104200e023b1f3525041533093d04141a386204322c085a04, 0x2347055d04])

private theorem ok_Table2_c8_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc24000080292c1029a4324b20 7 t_Table2_c8_6 = true := by
  decide

private def t_Table2_c8_7 : NatCert :=
  .branch 23 t_Table2_c8_5 t_Table2_c8_6

private theorem ok_Table2_c8_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc24000080292c1029a4b24b20 7 t_Table2_c8_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc24000080292c102184104300)
    (m2 := 0xc240000802104102184104300)
    (m3 := 0xc040000802104102184104300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_5 ok_Table2_c8_6

private def t_Table2_c8_8 : NatCert :=
  .branch 41 t_Table2_c8_4 t_Table2_c8_7

private theorem ok_Table2_c8_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc24000080292c1229a4b24b20 7 t_Table2_c8_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc240000802104100104324b20)
    (m2 := 0xc040000002104100104324300)
    (m3 := 0x4040000002104100104324300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_4 ok_Table2_c8_7

private def t_Table2_c8_9 : NatCert :=
  (.leaf [0x5c500e4a04082c3630041a38624404224c185e04150b0903335d052304, 0x3220145a04])

private theorem ok_Table2_c8_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x474011410014d100d05304b20 7 t_Table2_c8_9 = true := by
  decide

private def t_Table2_c8_10 : NatCert :=
  (.leaf [0x2341470504362c30031718020844020b1d631104291f3525041533093d04])

private theorem ok_Table2_c8_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80000009220691228a1a20b20 7 t_Table2_c8_10 = true := by
  decide

private def t_Table2_c8_11 : NatCert :=
  (.leaf [0x5d331705040b1d6311045e4c02473d02622002223802])

private theorem ok_Table2_c8_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc600010802108000520820820 6 t_Table2_c8_11 = true := by
  decide

private def t_Table2_c8_12 : NatCert :=
  (.leaf [0x2333355d040b631d2904170515110447413d031f2002225e4c03623802])

private theorem ok_Table2_c8_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc600010822128020da0a20820 7 t_Table2_c8_12 = true := by
  decide

private def t_Table2_c8_13 : NatCert :=
  .branch 37 t_Table2_c8_11 t_Table2_c8_12

private theorem ok_Table2_c8_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc600010822128022da0a20820 7 t_Table2_c8_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc600010822108000520820820)
    (m2 := 0xc600010802108000520820820)
    (m3 := 0xc600010802108000520820820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_11 ok_Table2_c8_12

private def t_Table2_c8_14 : NatCert :=
  (.leaf [0x0e320214386203202c1a30045a504a440436184c5e040b630215093d03])

private theorem ok_Table2_c8_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc440114102145100105304a00 7 t_Table2_c8_14 = true := by
  decide

private def t_Table2_c8_15 : NatCert :=
  (.leaf [0x20360232145a30042c504a0e04381a62440418224c5e041f3d02412502])

private theorem ok_Table2_c8_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4440114122145102585104000 7 t_Table2_c8_15 = true := by
  decide

private def t_Table2_c8_16 : NatCert :=
  (.leaf [0x3d014c5e024763021f0925031401624402])

private theorem ok_Table2_c8_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc400010902000002080100200 6 t_Table2_c8_16 = true := by
  decide

private def t_Table2_c8_17 : NatCert :=
  (.leaf [0x3238140e0420361a3004505a4a4404224c5e03473d021f092503626302])

private theorem ok_Table2_c8_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc440114902145002584104200 7 t_Table2_c8_17 = true := by
  decide

private def t_Table2_c8_18 : NatCert :=
  .branch 44 t_Table2_c8_16 t_Table2_c8_17

private theorem ok_Table2_c8_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc440114902145102584104200 7 t_Table2_c8_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc440114902000002080104200)
    (m2 := 0xc400010902000002080100200)
    (m3 := 0xc400010902000002080100200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_16 ok_Table2_c8_17

private def t_Table2_c8_19 : NatCert :=
  (.leaf [0x0529335d04473d4103151f0925041d6311034401621402504a2203])

private theorem ok_Table2_c8_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc2001049220080224a0320220 7 t_Table2_c8_19 = true := by
  decide

private def t_Table2_c8_20 : NatCert :=
  (.leaf [0x500147055d290438014c5e18033525410315333d0904631d1103])

private theorem ok_Table2_c8_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8600110822128022021220220 7 t_Table2_c8_20 = true := by
  decide

private def t_Table2_c8_21 : NatCert :=
  (.leaf [0x2c500e4a041a38624404145a3003224c185e04323302092502151102])

private theorem ok_Table2_c8_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x444011410010d102405324200 7 t_Table2_c8_21 = true := by
  decide

private def t_Table2_c8_22 : NatCert :=
  (.leaf [0x325a143004381a624404335d29050435412503631d1103151f093d04, 0x502c0e4a045e4c221804])

private theorem ok_Table2_c8_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011412212d1224a5324220 8 t_Table2_c8_22 = true := by
  decide

private def t_Table2_c8_23 : NatCert :=
  .branch 71 t_Table2_c8_21 t_Table2_c8_22

private theorem ok_Table2_c8_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492212d1224a5324220 8 t_Table2_c8_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc64011410010d1224a5324220)
    (m2 := 0x444011410010d102405324220)
    (m3 := 0x444011410010d102405324200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_21 ok_Table2_c8_22

private def t_Table2_c8_24 : NatCert :=
  .branch 32 t_Table2_c8_20 t_Table2_c8_23

private theorem ok_Table2_c8_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492212d1225a5324220 8 t_Table2_c8_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc640114922128022021220220)
    (m2 := 0xc640110822128022021220220)
    (m3 := 0x8600110822128022021220220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_20 ok_Table2_c8_23

private def t_Table2_c8_25 : NatCert :=
  .branch 54 t_Table2_c8_19 t_Table2_c8_24

private theorem ok_Table2_c8_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492216d1225a5324220 8 t_Table2_c8_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc6401149220080225a5324220)
    (m2 := 0xc2001049220080224a0320220)
    (m3 := 0xc2001049220080224a0320220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_19 ok_Table2_c8_24

private def t_Table2_c8_26 : NatCert :=
  .branch 23 t_Table2_c8_18 t_Table2_c8_25

private theorem ok_Table2_c8_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492216d1225a5b24220 8 t_Table2_c8_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc64011492216d102584104200)
    (m2 := 0xc640114902145102584104200)
    (m3 := 0xc440114902145102584104200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_18 ok_Table2_c8_25

private def t_Table2_c8_27 : NatCert :=
  .branch 11 t_Table2_c8_15 t_Table2_c8_26

private theorem ok_Table2_c8_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492216d1225a5b24a20 8 t_Table2_c8_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc64011492216d122585104000)
    (m2 := 0xc640114922145102585104000)
    (m3 := 0x4440114122145102585104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_15 ok_Table2_c8_26

private def t_Table2_c8_28 : NatCert :=
  .branch 35 t_Table2_c8_14 t_Table2_c8_27

private theorem ok_Table2_c8_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492216d122da5b24a20 8 t_Table2_c8_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc640114922145100105304a20)
    (m2 := 0xc640114102145100105304a00)
    (m3 := 0xc440114102145100105304a00) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_14 ok_Table2_c8_27

private def t_Table2_c8_29 : NatCert :=
  .branch 8 t_Table2_c8_13 t_Table2_c8_28

private theorem ok_Table2_c8_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc64011492216d122da5b24b20 8 t_Table2_c8_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc64011492216d122da0a20820)
    (m2 := 0xc640114922128022da0a20820)
    (m3 := 0xc600010822128022da0a20820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_13 ok_Table2_c8_28

private def t_Table2_c8_30 : NatCert :=
  .branch 92 t_Table2_c8_10 t_Table2_c8_29

private theorem ok_Table2_c8_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011492216d122da5b24b20 8 t_Table2_c8_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x800000092216d122da5b24b20)
    (m2 := 0x8000000922069122da5b24b20)
    (m3 := 0x80000009220691228a1a20b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_10 ok_Table2_c8_29

private def t_Table2_c8_31 : NatCert :=
  .branch 59 t_Table2_c8_9 t_Table2_c8_30

private theorem ok_Table2_c8_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011492296d122da5b24b20 8 t_Table2_c8_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc74011410014d102da5b24b20)
    (m2 := 0x474011410014d100d05304b20)
    (m3 := 0x474011410014d100d05304b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_9 ok_Table2_c8_30

private def t_Table2_c8_32 : NatCert :=
  .branch 64 t_Table2_c8_8 t_Table2_c8_31

private theorem ok_Table2_c8_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011493296d122da5b24b20 8 t_Table2_c8_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc74000080292c122da5b24b20)
    (m2 := 0xc24000080292c1229a4b24b20)
    (m3 := 0xc24000080292c1229a4b24b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_8 ok_Table2_c8_31

private def t_Table2_c8_33 : NatCert :=
  .branch 62 t_Table2_c8_3 t_Table2_c8_32

private theorem ok_Table2_c8_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011493696d122da5b24b20 8 t_Table2_c8_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc740010820869022da5b24b20)
    (m2 := 0x86000108208690228a1a24b20)
    (m3 := 0x86000108208690228a1a24b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_3 ok_Table2_c8_32

private def t_Table2_c8_34 : NatCert :=
  .branch 38 t_Table2_c8_2 t_Table2_c8_33

private theorem ok_Table2_c8_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011493696d126da5b24b20 8 t_Table2_c8_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc7401149368280208a1a24b20)
    (m2 := 0xc7000108368280208a1a24a20)
    (m3 := 0x87000108368280208a1a24a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c8_2 ok_Table2_c8_33

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_8`. -/
theorem Table2_104_chunk_8 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc74011493696d126da5b24b20 8 c = true :=
  ⟨t_Table2_c8_34, ok_Table2_c8_34⟩

end ForbiddenDifferences
