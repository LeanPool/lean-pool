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
# Branch-and-Bound Certificates for Table2 (Part 13)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c34_0 : NatCert :=
  (.leaf [0x8001224c5e400456381a2c047b015d690503736d2503])

private theorem ok_Table2_c34_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x108082200604010010100102404000020 8 t_Table2_c34_0 = true := by
  decide

private def t_Table2_c34_1 : NatCert :=
  (.leaf [0x5d6f295104800156381a2c04224c5e40046d732503])

private theorem ok_Table2_c34_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10008a000604210010100122404000000 8 t_Table2_c34_1 = true := by
  decide

private def t_Table2_c34_2 : NatCert :=
  (.leaf [
    0x2f75054b04235f070d04736d7d2504818002224c5e400456381a2c04,
    0x5d170b6f046963451b0429577b5104])

private theorem ok_Table2_c34_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32828a208e0c218210100922c0c8028a0 9 t_Table2_c34_2 = true := by
  decide

private def t_Table2_c34_3 : NatCert :=
  .branch 17 t_Table2_c34_1 t_Table2_c34_2

private theorem ok_Table2_c34_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32828a208e0c218210100922c0c8228a0 9 t_Table2_c34_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32828a208e0c218210100922404000000)
    (m2 := 0x32828a208e0c218010100122404000000)
    (m3 := 0x32828a000604210010100122404000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_1 ok_Table2_c34_2

private def t_Table2_c34_4 : NatCert :=
  .branch 29 t_Table2_c34_0 t_Table2_c34_3

private theorem ok_Table2_c34_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32828a208e0c218210100922c2c8228a0 9 t_Table2_c34_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32828a208e0c2182101001024040000a0)
    (m2 := 0x32828a208e0c010010100102404000020)
    (m3 := 0x328082200604010010100102404000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_0 ok_Table2_c34_3

private def t_Table2_c34_5 : NatCert :=
  (.leaf [0x2f756303736d250330365e03266e20037c7602])

private theorem ok_Table2_c34_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10686008400000000041806100000000 8 t_Table2_c34_5 = true := by
  decide

private def t_Table2_c34_6 : NatCert :=
  (.leaf [0x111b7b81042f694b0504235f070d046d737d25046e2620035e361803, 0x451d6f63040b295d5104])

private theorem ok_Table2_c34_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x22808e208e002082000408269290228a0 8 t_Table2_c34_6 = true := by
  decide

private def t_Table2_c34_7 : NatCert :=
  (.leaf [
    0x5d7b1b81046f290b51046d737d0d045f23072504266e20035e367c1804,
    0x111d6345042f3002754b690504])

private theorem ok_Table2_c34_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23828e208e002082000418269290228a0 9 t_Table2_c34_7 = true := by
  decide

private def t_Table2_c34_8 : NatCert :=
  .branch 118 t_Table2_c34_6 t_Table2_c34_7

private theorem ok_Table2_c34_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23868e208e002082000418269290228a0 9 t_Table2_c34_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22808e208e002082000418269290228a0)
    (m2 := 0x22808e208e002082000418269290228a0)
    (m3 := 0x22808e208e002082000408269290228a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_6 ok_Table2_c34_7

private def t_Table2_c34_9 : NatCert :=
  .branch 23 t_Table2_c34_5 t_Table2_c34_8

private theorem ok_Table2_c34_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23868e208e002082000418269298228a0 9 t_Table2_c34_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23868e208e00208200041806100000000)
    (m2 := 0x23868e208e00200000041806100000000)
    (m3 := 0x238686008400000000041806100000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_5 ok_Table2_c34_8

private def t_Table2_c34_10 : NatCert :=
  (.leaf [0x1a4402205a30035436187c047d0d021d114503072502])

private theorem ok_Table2_c34_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30000000041000300041002125022080 8 t_Table2_c34_10 = true := by
  decide

private def t_Table2_c34_11 : NatCert :=
  (.leaf [0x7a80024c4018037c7d020e72020d07027675021d114503])

private theorem ok_Table2_c34_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134640000000010210000000021026080 8 t_Table2_c34_11 = true := by
  decide

private def t_Table2_c34_12 : NatCert :=
  (.leaf [0x7c01070d024c4050031808027675021d1145037d25027a3802])

private theorem ok_Table2_c34_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34600000000110210100002021022180 8 t_Table2_c34_12 = true := by
  decide

private def t_Table2_c34_13 : NatCert :=
  (.leaf [0x111d7d0d04804c62037c4002181402444502767502072502])

private theorem ok_Table2_c34_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130600004000010310000002021122080 8 t_Table2_c34_13 = true := by
  decide

private def t_Table2_c34_14 : NatCert :=
  (.leaf [0x7a017d111d030d0e02367c023014024c182203767502072502])

private theorem ok_Table2_c34_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34600000000010000041002421126080 8 t_Table2_c34_14 = true := by
  decide

private def t_Table2_c34_15 : NatCert :=
  (.leaf [0x7c017a402203804c62030d017675023854021d1145037d2502])

private theorem ok_Table2_c34_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134600004001010210100002420022000 8 t_Table2_c34_15 = true := by
  decide

private def t_Table2_c34_16 : NatCert :=
  (.leaf [0x30017d0d024a0154365a180475011d114503072502726202])

private theorem ok_Table2_c34_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20240004041004200041002021022080 8 t_Table2_c34_16 = true := by
  decide

private def t_Table2_c34_17 : NatCert :=
  (.leaf [0x182240035014325a047d0d024c80024501111d7503072502])

private theorem ok_Table2_c34_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x120200000040110210004002421122080 8 t_Table2_c34_17 = true := by
  decide

private def t_Table2_c34_18 : NatCert :=
  (.leaf [0x4a0e506e0440684c22043654187c047d0d027675020725021d114503, 0x6280381a043214305a04])

private theorem ok_Table2_c34_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130604104041114210145002425126080 9 t_Table2_c34_18 = true := by
  decide

private def t_Table2_c34_19 : NatCert :=
  .branch 114 t_Table2_c34_17 t_Table2_c34_18

private theorem ok_Table2_c34_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130644104041114210145002425126080 9 t_Table2_c34_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x120200000041114210145002425126080)
    (m2 := 0x120200000040110210145002425126080)
    (m3 := 0x120200000040110210004002421126080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_17 ok_Table2_c34_18

private def t_Table2_c34_20 : NatCert :=
  .branch 122 t_Table2_c34_16 t_Table2_c34_19

private theorem ok_Table2_c34_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114210145002425126080 9 t_Table2_c34_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20240004041114210145002425126080)
    (m2 := 0x20240004041004210145002425126080)
    (m3 := 0x20240004041004200041002025126080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_16 ok_Table2_c34_19

private def t_Table2_c34_21 : NatCert :=
  .branch 8 t_Table2_c34_15 t_Table2_c34_20

private theorem ok_Table2_c34_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114210145002425126180 9 t_Table2_c34_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134644104041114210145002420022000)
    (m2 := 0x134644104041114210100002420022000)
    (m3 := 0x134644104001010210100002420022000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_15 ok_Table2_c34_20

private def t_Table2_c34_22 : NatCert :=
  .branch 68 t_Table2_c34_14 t_Table2_c34_21

private theorem ok_Table2_c34_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114310145002425126180 9 t_Table2_c34_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134644104040010000041002425126180)
    (m2 := 0x134600000000010000041002421126180)
    (m3 := 0x34600000000010000041002421126080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_14 ok_Table2_c34_21

private def t_Table2_c34_23 : NatCert :=
  .branch 44 t_Table2_c34_13 t_Table2_c34_22

private theorem ok_Table2_c34_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114310145102425126180 9 t_Table2_c34_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134644104041114310000002021126180)
    (m2 := 0x134644104000010310000002021122080)
    (m3 := 0x130600004000010310000002021122080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_13 ok_Table2_c34_22

private def t_Table2_c34_24 : NatCert :=
  .branch 32 t_Table2_c34_12 t_Table2_c34_23

private theorem ok_Table2_c34_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114310145102525126180 9 t_Table2_c34_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134644104041114310140002021022180)
    (m2 := 0x134644104040110210100002021022180)
    (m3 := 0x134600000000110210100002021022180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_12 ok_Table2_c34_23

private def t_Table2_c34_25 : NatCert :=
  .branch 38 t_Table2_c34_11 t_Table2_c34_24

private theorem ok_Table2_c34_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134644104041114310145106525126180 9 t_Table2_c34_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134644104041114310000000021026180)
    (m2 := 0x134644104000010210000000021026080)
    (m3 := 0x134640000000010210000000021026080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_11 ok_Table2_c34_24

private def t_Table2_c34_26 : NatCert :=
  .branch 116 t_Table2_c34_10 t_Table2_c34_25

private theorem ok_Table2_c34_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134744104041114310145106525126180 9 t_Table2_c34_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30000000041114310145106525126180)
    (m2 := 0x30000000041000300145106525126180)
    (m3 := 0x30000000041000300041002125126180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_10 ok_Table2_c34_25

private def t_Table2_c34_27 : NatCert :=
  (.leaf [0x30011a44022f576303205a5c036d250254367c03])

private theorem ok_Table2_c34_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10002008149000100041802104000000 8 t_Table2_c34_27 = true := by
  decide

private def t_Table2_c34_28 : NatCert :=
  (.leaf [0x30011a4402296f51035436187c04205a5c036d2502])

private theorem ok_Table2_c34_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1000a000141200100041022105000000 8 t_Table2_c34_28 = true := by
  decide

private def t_Table2_c34_29 : NatCert :=
  (.leaf [0x3001361802541a4403205a5c037c7b026905026d2502])

private theorem ok_Table2_c34_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18002200141000100041002105000020 8 t_Table2_c34_29 = true := by
  decide

private def t_Table2_c34_30 : NatCert :=
  (.leaf [0x577b1b81046f69054b046d7d2503235f070d042f300236187c035c01, 0x630b295104])

private theorem ok_Table2_c34_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a2089082080000418228090028a0 8 t_Table2_c34_30 = true := by
  decide

private def t_Table2_c34_31 : NatCert :=
  (.leaf [0x6f69054b046d7d2503235f070d041a30025436187c04205a5c03, 0x2f290245630b5104577b1b8104])

private theorem ok_Table2_c34_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a20894920820004182290d0028a0 9 t_Table2_c34_31 = true := by
  decide

private def t_Table2_c34_32 : NatCert :=
  .branch 68 t_Table2_c34_30 t_Table2_c34_31

private theorem ok_Table2_c34_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a20894920830004182290d0028a0 9 t_Table2_c34_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23800a20894820800004182290d0028a0)
    (m2 := 0x23800a2089082080000418228090028a0)
    (m3 := 0x23800a2089082080000418228090028a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_30 ok_Table2_c34_31

private def t_Table2_c34_33 : NatCert :=
  .branch 29 t_Table2_c34_29 t_Table2_c34_32

private theorem ok_Table2_c34_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a20894920830004182292d0028a0 9 t_Table2_c34_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23800a2089492083000410021050000a0)
    (m2 := 0x23800a208949000100041002105000020)
    (m3 := 0x238002200141000100041002105000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_29 ok_Table2_c34_32

private def t_Table2_c34_34 : NatCert :=
  .branch 17 t_Table2_c34_28 t_Table2_c34_33

private theorem ok_Table2_c34_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a20894920830004182292d0228a0 9 t_Table2_c34_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23800a208949208300041822105000000)
    (m2 := 0x23800a208949208100041022105000000)
    (m3 := 0x23800a000141200100041022105000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_28 ok_Table2_c34_33

private def t_Table2_c34_35 : NatCert :=
  .branch 23 t_Table2_c34_27 t_Table2_c34_34

private theorem ok_Table2_c34_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23800a20894920830004182292d8228a0 9 t_Table2_c34_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23800a208949208300041802104000000)
    (m2 := 0x23800a208949200100041802104000000)
    (m3 := 0x238002008149000100041802104000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_27 ok_Table2_c34_34

private def t_Table2_c34_36 : NatCert :=
  (.leaf [0x3036542c04632f755704736d2503260844037c7602])

private theorem ok_Table2_c34_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10682008009000100041906000000100 8 t_Table2_c34_36 = true := by
  decide

private def t_Table2_c34_37 : NatCert :=
  (.leaf [
    0x504a540e041a386214045e224c40047a807c760463752f5704736d2503,
    0x26202c36046e724468043032085a04])

private theorem ok_Table2_c34_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1146c610c449114110145906504104100 9 t_Table2_c34_37 = true := by
  decide

private def t_Table2_c34_38 : NatCert :=
  .branch 92 t_Table2_c34_36 t_Table2_c34_37

private theorem ok_Table2_c34_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1146c610c549114110145906504104100 9 t_Table2_c34_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1146c2008009000110145906504104100)
    (m2 := 0x10682008009000100041906504104100)
    (m3 := 0x10682008009000100041906000000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_36 ok_Table2_c34_37

private def t_Table2_c34_39 : NatCert :=
  (.leaf [0x44386280045c4a226804634581031d0d5f03517b027d6d7325047c1802, 0x6e7a500e04])

private theorem ok_Table2_c34_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c08610c900304300100002421006000 8 t_Table2_c34_39 = true := by
  decide

private def t_Table2_c34_40 : NatCert :=
  (.leaf [0x6e017a6822035c4a500e043844806204697b027c18026d732503])

private theorem ok_Table2_c34_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c086304100104100100002401004000 8 t_Table2_c34_40 = true := by
  decide

private def t_Table2_c34_41 : NatCert :=
  (.leaf [0x6e017a2268035c504a0e0438448062046f5129036d257303187c02])

private theorem ok_Table2_c34_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11408e104100304100100022401004000 8 t_Table2_c34_41 = true := by
  decide

private def t_Table2_c34_42 : NatCert :=
  (.leaf [0x6e7a025c504a220480386244040e0d027d8102290b51032507027c1802])

private theorem ok_Table2_c34_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x334004004100304100100022401006880 8 t_Table2_c34_42 = true := by
  decide

private def t_Table2_c34_43 : NatCert :=
  (.leaf [
    0x7a6e0e50045c4a2268040d736d7d04446238800423255f07047c1802,
    0x6f7b81290463450b1b045751754b04])

private theorem ok_Table2_c34_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c28e10c90830c300100022c09006880 9 t_Table2_c34_43 = true := by
  decide

private def t_Table2_c34_44 : NatCert :=
  .branch 105 t_Table2_c34_42 t_Table2_c34_43

private theorem ok_Table2_c34_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c28e30c90830c300100022c09006880 9 t_Table2_c34_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33400400410030c300100022c09006880)
    (m2 := 0x334004004100304100100022c09006880)
    (m3 := 0x334004004100304100100022401006880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_42 ok_Table2_c34_43

private def t_Table2_c34_45 : NatCert :=
  .branch 17 t_Table2_c34_41 t_Table2_c34_44

private theorem ok_Table2_c34_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c28e30c90830c300100022c09026880 9 t_Table2_c34_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c28e30c90830c300100022401004000)
    (m2 := 0x33c28e30c90830c100100022401004000)
    (m3 := 0x33c28e104100304100100022401004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_41 ok_Table2_c34_44

private def t_Table2_c34_46 : NatCert :=
  .branch 29 t_Table2_c34_40 t_Table2_c34_45

private theorem ok_Table2_c34_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c28e30c90830c300100022c29026880 9 t_Table2_c34_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c28e30c90830c300100002401004080)
    (m2 := 0x33c28e30c908104100100002401004000)
    (m3 := 0x33c086304100104100100002401004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_40 ok_Table2_c34_45

private def t_Table2_c34_47 : NatCert :=
  .branch 5 t_Table2_c34_39 t_Table2_c34_46

private theorem ok_Table2_c34_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c28e30c90830c300100022c290268a0 9 t_Table2_c34_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c28e30c90830c300100022c29006000)
    (m2 := 0x33c28e30c90830c300100002421006000)
    (m3 := 0x33c28e30c900304300100002421006000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_39 ok_Table2_c34_46

private def t_Table2_c34_48 : NatCert :=
  (.leaf [0x180136542c036d2573036f295103260844037c7602])

private theorem ok_Table2_c34_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1048a000001200100040126001000100 8 t_Table2_c34_48 = true := by
  decide

private def t_Table2_c34_49 : NatCert :=
  (.leaf [0x180136542c03736d2503260844037b016905027c7602])

private theorem ok_Table2_c34_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18482200001000100040106001000120 8 t_Table2_c34_49 = true := by
  decide

private def t_Table2_c34_50 : NatCert :=
  (.leaf [0x0701257d027c180236082c03265444030d29026d451b03])

private theorem ok_Table2_c34_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30002000001000300040126009002180 8 t_Table2_c34_50 = true := by
  decide

private def t_Table2_c34_51 : NatCert :=
  (.leaf [0x252f2307042c01543618037d0d0208264403571b027c7602])

private theorem ok_Table2_c34_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30400000009000100040906809002180 8 t_Table2_c34_51 = true := by
  decide

private def t_Table2_c34_52 : NatCert :=
  (.leaf [0x1b577b8104290b51630407235f0d040818025426362c044544027c7602, 0x2f694b05047d736d2504])

private theorem ok_Table2_c34_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2384822088092083000409268090029a0 9 t_Table2_c34_52 = true := by
  decide

private def t_Table2_c34_53 : NatCert :=
  .branch 111 t_Table2_c34_51 t_Table2_c34_52

private theorem ok_Table2_c34_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23848a2088092083000409268090029a0 9 t_Table2_c34_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x304000000092083000409268090029a0)
    (m2 := 0x304000000090001000409268090029a0)
    (m3 := 0x304000000090001000409068090029a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_51 ok_Table2_c34_52

private def t_Table2_c34_54 : NatCert :=
  .branch 117 t_Table2_c34_50 t_Table2_c34_53

private theorem ok_Table2_c34_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23868a2088092083000409268090029a0 9 t_Table2_c34_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x300020008092083000409268090029a0)
    (m2 := 0x300020000010003000409268090029a0)
    (m3 := 0x300020000010003000401260090029a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_50 ok_Table2_c34_53

private def t_Table2_c34_55 : NatCert :=
  .branch 29 t_Table2_c34_49 t_Table2_c34_54

private theorem ok_Table2_c34_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23868a2088092083000409268290029a0 9 t_Table2_c34_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23868a2088092083000401060010001a0)
    (m2 := 0x23868a208809000100040106001000120)
    (m3 := 0x238482200001000100040106001000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_49 ok_Table2_c34_54

private def t_Table2_c34_56 : NatCert :=
  .branch 17 t_Table2_c34_48 t_Table2_c34_55

private theorem ok_Table2_c34_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23868a2088092083000409268290229a0 9 t_Table2_c34_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23868a208809208300040926001000100)
    (m2 := 0x23868a208809208100040126001000100)
    (m3 := 0x23868a000001200100040126001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_48 ok_Table2_c34_55

private def t_Table2_c34_57 : NatCert :=
  (.leaf [0x7c185e40047a4c768004232f07030d7d020e720211571b03])

private theorem ok_Table2_c34_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134440000408010010000800809026080 8 t_Table2_c34_57 = true := by
  decide

private def t_Table2_c34_58 : NatCert :=
  (.leaf [0x4a01224c405e047d2502070d027c7602505a320323112f5704])

private theorem ok_Table2_c34_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30400000448114010004802c00022080 8 t_Table2_c34_58 = true := by
  decide

private def t_Table2_c34_59 : NatCert :=
  (.leaf [0x4c5e40032f7d250323070d037c76021814028062440311571b03])

private theorem ok_Table2_c34_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130400004408010110000802809122080 8 t_Table2_c34_59 = true := by
  decide

private def t_Table2_c34_60 : NatCert :=
  (.leaf [
    0x5a081814044c685e62047a807c7604232f0725047d0d0211571b03,
    0x0e362032044438725404504a224004])

private theorem ok_Table2_c34_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134440104449114110144802d09126180 9 t_Table2_c34_60 = true := by
  decide

private def t_Table2_c34_61 : NatCert :=
  .branch 44 t_Table2_c34_59 t_Table2_c34_60

private theorem ok_Table2_c34_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134440104449114110144902d09126180 9 t_Table2_c34_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134440104449114110000802809126180)
    (m2 := 0x134440104408010110000802809122080)
    (m3 := 0x130400004408010110000802809122080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_59 ok_Table2_c34_60

private def t_Table2_c34_62 : NatCert :=
  .branch 26 t_Table2_c34_58 t_Table2_c34_61

private theorem ok_Table2_c34_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134440104449114110144902d0d126180 9 t_Table2_c34_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134440104449114110144802c00022080)
    (m2 := 0x134440104449114010004802c00022080)
    (m3 := 0x134400000448114010004802c00022080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_58 ok_Table2_c34_61

private def t_Table2_c34_63 : NatCert :=
  .branch 38 t_Table2_c34_57 t_Table2_c34_62

private theorem ok_Table2_c34_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134440104449114110144906d0d126180 9 t_Table2_c34_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x134440104449114110000800809026180)
    (m2 := 0x134440104408010010000800809026080)
    (m3 := 0x134440000408010010000800809026080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_57 ok_Table2_c34_62

private def t_Table2_c34_64 : NatCert :=
  (.leaf [0x4c5e3603222c027a7c7603180e14036d257303295102])

private theorem ok_Table2_c34_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14482000400210000040122401104000 8 t_Table2_c34_64 = true := by
  decide

private def t_Table2_c34_65 : NatCert :=
  (.leaf [0x5e4c3603222c02180e14035f7d25037a7c76030d070b03])

private theorem ok_Table2_c34_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34400000c00010000040102401106880 8 t_Table2_c34_65 = true := by
  decide

private def t_Table2_c34_66 : NatCert :=
  (.leaf [0x0d0107736d2504365e021d63022f4b0503222c02180e14034c7602])

private theorem ok_Table2_c34_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x4820084000180000409024211060a0 8 t_Table2_c34_66 = true := by
  decide

private def t_Table2_c34_67 : NatCert :=
  (.leaf [
    0x6d73251b04630b2951041d2f7d81044c5e2203362c027a7c7603180e1403,
    0x235f0d07047569054b04])

private theorem ok_Table2_c34_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x234682208c00218000040922c291068a0 9 t_Table2_c34_67 = true := by
  decide

private def t_Table2_c34_68 : NatCert :=
  .branch 123 t_Table2_c34_66 t_Table2_c34_67

private theorem ok_Table2_c34_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c682208c00218000040922c291068a0 9 t_Table2_c34_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x482008c00218000040922c291068a0)
    (m2 := 0x482008400018000040922c291068a0)
    (m3 := 0x4820084000180000409024291068a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_66 ok_Table2_c34_67

private def t_Table2_c34_69 : NatCert :=
  .branch 87 t_Table2_c34_65 t_Table2_c34_68

private theorem ok_Table2_c34_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c682208c08218000040922c291068a0 9 t_Table2_c34_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23c682000c00010000040922c291068a0)
    (m2 := 0x34400000c000100000401024291068a0)
    (m3 := 0x34400000c00010000040102401106880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_65 ok_Table2_c34_68

private def t_Table2_c34_70 : NatCert :=
  .branch 17 t_Table2_c34_64 t_Table2_c34_69

private theorem ok_Table2_c34_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c682208c08218000040922c291268a0 9 t_Table2_c34_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23c682208c08218000040922401104000)
    (m2 := 0x23c682208c08218000040122401104000)
    (m3 := 0x23c682000400210000040122401104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_64 ok_Table2_c34_69

private def t_Table2_c34_71 : NatCert :=
  (.leaf [
    0x7b290b51044c5e184004754b6905047d6d730d0407235f2504807c7603,
    0x111d572f0414620263451b8104])

private theorem ok_Table2_c34_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868220cc082182100008228291228a0 9 t_Table2_c34_71 = true := by
  decide

private def t_Table2_c34_72 : NatCert :=
  (.leaf [0x36541a03185a14033822024c76027c7b02732502690502])

private theorem ok_Table2_c34_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18480200041010000140002405100020 8 t_Table2_c34_72 = true := by
  decide

private def t_Table2_c34_73 : NatCert :=
  (.leaf [
    0x505a0832041a3814620418365e40044c8076037a7c7b03736d2503690502,
    0x26222068044a0e725404])

private theorem ok_Table2_c34_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c4c2304441114010144006505104120 9 t_Table2_c34_73 = true := by
  decide

private def t_Table2_c34_74 : NatCert :=
  .branch 110 t_Table2_c34_72 t_Table2_c34_73

private theorem ok_Table2_c34_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c4c6304441114010144006505104120 9 t_Table2_c34_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18480200041114010144006505104120)
    (m2 := 0x18480200041010000144006505104120)
    (m3 := 0x18480200041010000140002405104120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_72 ok_Table2_c34_73

private def t_Table2_c34_75 : NatCert :=
  (.leaf [
    0x1a723836043214085a044c5e1840047a807c76046d257303512902,
    0x26626e03500e5403204a682204])

private theorem ok_Table2_c34_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144c6104441314010144026505104100 9 t_Table2_c34_75 = true := by
  decide

private def t_Table2_c34_76 : NatCert :=
  (.leaf [
    0x7523514b040d736d07045f7b7d037c7a7680044c5e401804720e02,
    0x572f690363452981040b051b03])

private theorem ok_Table2_c34_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c2208c082182100008208090068a0 9 t_Table2_c34_76 = true := by
  decide

private def t_Table2_c34_77 : NatCert :=
  (.leaf [0x5f01737d256d0468200269234b03721a3803365e18035781027c807603])

private theorem ok_Table2_c34_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3304c2300c08008000140002905000000 8 t_Table2_c34_77 = true := by
  decide

private def t_Table2_c34_78 : NatCert :=
  (.leaf [
    0x736d7d25042f75054b04235f070d046820027276021a8038037c365e1804,
    0x691b63450457297b8104])

private theorem ok_Table2_c34_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3386c2308c0800820014082290d0020a0 9 t_Table2_c34_78 = true := by
  decide

private def t_Table2_c34_79 : NatCert :=
  .branch 11 t_Table2_c34_77 t_Table2_c34_78

private theorem ok_Table2_c34_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3386c2308c0800820014082290d0028a0 9 t_Table2_c34_79 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3386c2308c08008200140822905000000)
    (m2 := 0x3386c2308c08008200140002905000000)
    (m3 := 0x3386c2300c08008000140002905000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_77 ok_Table2_c34_78

private def t_Table2_c34_80 : NatCert :=
  (.leaf [
    0x145a0832045e686e62047b5102184c2240045f0d027a807c7604,
    0x0e201a36046d731b03724a385404])

private theorem ok_Table2_c34_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c4c6104c4121401014400050d106100 9 t_Table2_c34_80 = true := by
  decide

private def t_Table2_c34_81 : NatCert :=
  (.leaf [0x3608325a04684c4022041a381462047a807c76045f7d2503070d0b03, 0x0e18025e6e0220724a5404])

private theorem ok_Table2_c34_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134444104c41014010144002505106980 9 t_Table2_c34_81 = true := by
  decide

private def t_Table2_c34_82 : NatCert :=
  (.leaf [0x6e011462020d070281017d25024a2202807a7603290b5103])

private theorem ok_Table2_c34_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x324404004000204000000022400102880 8 t_Table2_c34_82 = true := by
  decide

private def t_Table2_c34_83 : NatCert :=
  (.leaf [0x4a08020d01545a1803072502207262037d8102290b5103])

private theorem ok_Table2_c34_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x220040004041204000000022101002980 8 t_Table2_c34_83 = true := by
  decide

private def t_Table2_c34_84 : NatCert :=
  (.leaf [0x6201206e4a03803832030d01817d02072502727602290b5103])

private theorem ok_Table2_c34_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x320444004000204000104022100002880 8 t_Table2_c34_84 = true := by
  decide

private def t_Table2_c34_85 : NatCert :=
  (.leaf [0x204a545a045e4c224004727c76030d07028081027d2502290b5103, 0x0e6e32080438141a6204])

private theorem ok_Table2_c34_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x330444004441214010104022504106980 9 t_Table2_c34_85 = true := by
  decide

private def t_Table2_c34_86 : NatCert :=
  .branch 24 t_Table2_c34_84 t_Table2_c34_85

private theorem ok_Table2_c34_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x330444004441214010104022505106980 9 t_Table2_c34_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x330444004441214010104022100002880)
    (m2 := 0x330444004441204000104022100002880)
    (m3 := 0x330444004000204000104022100002880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_84 ok_Table2_c34_85

private def t_Table2_c34_87 : NatCert :=
  .branch 122 t_Table2_c34_83 t_Table2_c34_86

private theorem ok_Table2_c34_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x334444004441214010104022505106980 9 t_Table2_c34_87 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x220040004441214010104022505106980)
    (m2 := 0x220040004041204010104022505106980)
    (m3 := 0x220040004041204000000022105106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_83 ok_Table2_c34_86

private def t_Table2_c34_88 : NatCert :=
  .branch 54 t_Table2_c34_82 t_Table2_c34_87

private theorem ok_Table2_c34_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x334444004441214010144022505106980 9 t_Table2_c34_88 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x334444004441214000000022505106980)
    (m2 := 0x334444004000204000000022400102880)
    (m3 := 0x324404004000204000000022400102880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_82 ok_Table2_c34_87

private def t_Table2_c34_89 : NatCert :=
  (.leaf [0x0b290d03754b05030723255f04817d02544a0208365a180472206203, 0x731b0263456d5104])

private theorem ok_Table2_c34_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2202c200c84120c2000400229090029a0 9 t_Table2_c34_89 = true := by
  decide

private def t_Table2_c34_90 : NatCert :=
  (.leaf [0x628014036d07730d047b0b29510463451b81047d5f2503234b0503757602, 0x6e014a682203])

private theorem ok_Table2_c34_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32868610c80020c200000022c081028a0 9 t_Table2_c34_90 = true := by
  decide

private def t_Table2_c34_91 : NatCert :=
  (.leaf [0x5f07250375054b036d0d7d032322025a015e184c400432148003, 0x0b29517b046345811b04])

private theorem ok_Table2_c34_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x328202008c40218210004022c091028a0 9 t_Table2_c34_91 = true := by
  decide

private def t_Table2_c34_92 : NatCert :=
  (.leaf [0x4a5a08030e143832045e684c40046d7302807c7603817d021b63450b04, 0x6e2062031a185403])

private theorem ok_Table2_c34_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33048610c44101421010400010d104900 9 t_Table2_c34_92 = true := by
  decide

private def t_Table2_c34_93 : NatCert :=
  (.leaf [0x07736d0d047d5f2503621a020b1b0503185e027c760280143203, 0x7b7581036329455104])

private theorem ok_Table2_c34_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868200cc0020020000402200d1028a0 9 t_Table2_c34_93 = true := by
  decide

private def t_Table2_c34_94 : NatCert :=
  (.leaf [0x076d730d0463451b81043801184c5e40047d5f2503754b05037c7602, 0x08017b0b295104])

private theorem ok_Table2_c34_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x238682008c002182101000220090029a0 9 t_Table2_c34_94 = true := by
  decide

private def t_Table2_c34_95 : NatCert :=
  (.leaf [
    0x63451b81040e1a543804184c2240047d5f2503754b0503807c7603,
    0x5e686e620414325a08047b0b295104076d730d04])

private theorem ok_Table2_c34_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868610cc4121821010402240d1069a0 10 t_Table2_c34_95 = true := by
  decide

private def t_Table2_c34_96 : NatCert :=
  .branch 32 t_Table2_c34_94 t_Table2_c34_95

private theorem ok_Table2_c34_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868610cc4121821010402250d1069a0 10 t_Table2_c34_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33868610cc412182101000220090029a0)
    (m2 := 0x33868610cc402182101000220090029a0)
    (m3 := 0x338682008c002182101000220090029a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_94 ok_Table2_c34_95

private def t_Table2_c34_97 : NatCert :=
  .branch 74 t_Table2_c34_93 t_Table2_c34_96

private theorem ok_Table2_c34_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868610cc4121c21010402250d1069a0 10 t_Table2_c34_97 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33868610cc0020020000402250d1069a0)
    (m2 := 0x33868200cc0020020000402200d1069a0)
    (m3 := 0x33868200cc0020020000402200d1028a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_93 ok_Table2_c34_96

private def t_Table2_c34_98 : NatCert :=
  .branch 35 t_Table2_c34_92 t_Table2_c34_97

private theorem ok_Table2_c34_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33868610cc4121c210104022d0d1069a0 10 t_Table2_c34_98 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33868610cc4121c21010400010d1069a0)
    (m2 := 0x33868610cc4101421010400010d104900)
    (m3 := 0x33048610c44101421010400010d104900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_92 ok_Table2_c34_97

private def t_Table2_c34_99 : NatCert :=
  .branch 114 t_Table2_c34_91 t_Table2_c34_98

private theorem ok_Table2_c34_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3386c610cc4121c210104022d0d1069a0 10 t_Table2_c34_99 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x328202008c4121c210104022d0d1069a0)
    (m2 := 0x328202008c40218210104022d0d1069a0)
    (m3 := 0x328202008c40218210004022c091069a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_91 ok_Table2_c34_98

private def t_Table2_c34_100 : NatCert :=
  .branch 54 t_Table2_c34_90 t_Table2_c34_99

private theorem ok_Table2_c34_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3386c610cc4121c210144022d0d1069a0 10 t_Table2_c34_100 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x3386c610cc4121c200000022d0d1069a0)
    (m2 := 0x3386c610c80020c200000022c081028a0)
    (m3 := 0x32868610c80020c200000022c081028a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_90 ok_Table2_c34_99

private def t_Table2_c34_101 : NatCert :=
  .branch 122 t_Table2_c34_89 t_Table2_c34_100

private theorem ok_Table2_c34_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c610cc4121c210144022d0d1069a0 10 t_Table2_c34_101 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2202c200cc4121c210144022d0d1069a0)
    (m2 := 0x2202c200c84120c210144022d0d1069a0)
    (m3 := 0x2202c200c84120c20004002290d1069a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_89 ok_Table2_c34_100

private def t_Table2_c34_102 : NatCert :=
  .branch 105 t_Table2_c34_88 t_Table2_c34_101

private theorem ok_Table2_c34_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4121c210144022d0d1069a0 10 t_Table2_c34_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33444400444121c210144022d0d1069a0)
    (m2 := 0x334444004441214010144022d0d1069a0)
    (m3 := 0x3344440044412140101440225051069a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_88 ok_Table2_c34_101

private def t_Table2_c34_103 : NatCert :=
  .branch 87 t_Table2_c34_81 t_Table2_c34_102

private theorem ok_Table2_c34_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4921c210144022d0d1069a0 10 t_Table2_c34_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c6104c41014010144022d0d1069a0)
    (m2 := 0x134444104c4101401014400250d1069a0)
    (m3 := 0x134444104c41014010144002505106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_81 ok_Table2_c34_102

private def t_Table2_c34_104 : NatCert :=
  .branch 47 t_Table2_c34_80 t_Table2_c34_103

private theorem ok_Table2_c34_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4921c210144822d0d1069a0 10 t_Table2_c34_104 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc4921c21014400050d1069a0)
    (m2 := 0x33c6c6304c4121401014400050d106100)
    (m3 := 0x11c4c6104c4121401014400050d106100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_80 ok_Table2_c34_103

private def t_Table2_c34_105 : NatCert :=
  .branch 80 t_Table2_c34_79 t_Table2_c34_104

private theorem ok_Table2_c34_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c210144822d0d1069a0 10 t_Table2_c34_105 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c6308c08008200144822d0d1069a0)
    (m2 := 0x3386c2308c0800820014082290d1069a0)
    (m3 := 0x3386c2308c0800820014082290d0028a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_79 ok_Table2_c34_104

private def t_Table2_c34_106 : NatCert :=
  .branch 38 t_Table2_c34_76 t_Table2_c34_105

private theorem ok_Table2_c34_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c210144826d0d1069a0 10 t_Table2_c34_106 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc4931c2100008208090069a0)
    (m2 := 0x33c6c630cc082182100008208090068a0)
    (m3 := 0x33c6c2208c082182100008208090068a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_76 ok_Table2_c34_105

private def t_Table2_c34_107 : NatCert :=
  .branch 17 t_Table2_c34_75 t_Table2_c34_106

private theorem ok_Table2_c34_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c210144826d0d1269a0 10 t_Table2_c34_107 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc4931c210144826505104100)
    (m2 := 0x33c6c630cc4931c010144026505104100)
    (m3 := 0x33c6c6104441314010144026505104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_75 ok_Table2_c34_106

private def t_Table2_c34_108 : NatCert :=
  .branch 29 t_Table2_c34_74 t_Table2_c34_107

private theorem ok_Table2_c34_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c210144826d2d1269a0 10 t_Table2_c34_108 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc4931c2101440065051041a0)
    (m2 := 0x33c6c630cc49114010144006505104120)
    (m3 := 0x33c4c6304441114010144006505104120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_74 ok_Table2_c34_107

private def t_Table2_c34_109 : NatCert :=
  .branch 44 t_Table2_c34_71 t_Table2_c34_108

private theorem ok_Table2_c34_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c210144926d2d1269a0 10 t_Table2_c34_109 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc4931c2100008228291269a0)
    (m2 := 0x33c6c630cc082182100008228291228a0)
    (m3 := 0x33868220cc082182100008228291228a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_71 ok_Table2_c34_108

private def t_Table2_c34_110 : NatCert :=
  .branch 68 t_Table2_c34_70 t_Table2_c34_109

private theorem ok_Table2_c34_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6c630cc4931c310144926d2d1269a0 10 t_Table2_c34_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6c630cc48218000040926d2d1269a0)
    (m2 := 0x33c682208c08218000040922c291269a0)
    (m3 := 0x23c682208c08218000040922c291268a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_70 ok_Table2_c34_109

private def t_Table2_c34_111 : NatCert :=
  .branch 111 t_Table2_c34_63 t_Table2_c34_110

private theorem ok_Table2_c34_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6ce30cc4931c310144926d2d1269a0 10 t_Table2_c34_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x13444010444931c310144926d2d1269a0)
    (m2 := 0x134440104449114110144926d2d1269a0)
    (m3 := 0x134440104449114110144906d0d1269a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_63 ok_Table2_c34_110

private def t_Table2_c34_112 : NatCert :=
  .branch 92 t_Table2_c34_56 t_Table2_c34_111

private theorem ok_Table2_c34_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6ce30cd4931c310144926d2d1269a0 10 t_Table2_c34_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6ca208809208310144926d2d1269a0)
    (m2 := 0x23868a208809208300040926d2d1269a0)
    (m3 := 0x23868a2088092083000409268290229a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_56 ok_Table2_c34_111

private def t_Table2_c34_113 : NatCert :=
  .branch 48 t_Table2_c34_47 t_Table2_c34_112

private theorem ok_Table2_c34_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6ce30cd4931c310145926d2d1269a0 10 t_Table2_c34_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6ce30cd4931c300100022c2d1269a0)
    (m2 := 0x33c6ce30c90830c300100022c290268a0)
    (m3 := 0x33c28e30c90830c300100022c290268a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_47 ok_Table2_c34_112

private def t_Table2_c34_114 : NatCert :=
  .branch 23 t_Table2_c34_38 t_Table2_c34_113

private theorem ok_Table2_c34_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c6ce30cd4931c310145926d2d9269a0 10 t_Table2_c34_114 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c6ce30cd4931c310145906504104100)
    (m2 := 0x33c6ce30cd49314110145906504104100)
    (m3 := 0x33c6c610c549114110145906504104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_38 ok_Table2_c34_113

private def t_Table2_c34_115 : NatCert :=
  .branch 116 t_Table2_c34_35 t_Table2_c34_114

private theorem ok_Table2_c34_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c7ce30cd4931c310145926d2d9269a0 10 t_Table2_c34_115 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23800a208d4931c310145926d2d9269a0)
    (m2 := 0x23800a208949208300145926d2d9269a0)
    (m3 := 0x23800a20894920830004182292d9269a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_35 ok_Table2_c34_114

private def t_Table2_c34_116 : NatCert :=
  .branch 93 t_Table2_c34_26 t_Table2_c34_115

private theorem ok_Table2_c34_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c7ce30cf4931c310145926d2d9269a0 10 t_Table2_c34_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c7c4104041114310145926d2d9269a0)
    (m2 := 0x134744104041114310145106d2d9269a0)
    (m3 := 0x134744104041114310145106525126180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_26 ok_Table2_c34_115

private def t_Table2_c34_117 : NatCert :=
  .branch 86 t_Table2_c34_9 t_Table2_c34_116

private theorem ok_Table2_c34_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c7ce30cf4d31c310145926d2d9269a0 10 t_Table2_c34_117 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c7ce208e00208210145926d2d9269a0)
    (m2 := 0x23868e208e0020820004182692d9269a0)
    (m3 := 0x23868e208e002082000418269298228a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_9 ok_Table2_c34_116

private def t_Table2_c34_118 : NatCert :=
  .branch 120 t_Table2_c34_4 t_Table2_c34_117

private theorem ok_Table2_c34_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d7ce30cf4d31c310145926d2d9269a0 10 t_Table2_c34_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32828a20cf4d31c310145926d2d9269a0)
    (m2 := 0x32828a208e0c218210145926d2d9269a0)
    (m3 := 0x32828a208e0c218210100922c2d9269a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c34_4 ok_Table2_c34_117

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_34`. -/
theorem Table2_132_chunk_34 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d7ce30cf4d31c310145926d2d9269a0 10 c = true :=
  ⟨t_Table2_c34_118, ok_Table2_c34_118⟩

end ForbiddenDifferences
