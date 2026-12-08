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
# Branch-and-Bound Certificates for Table2 (Part 5)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c13_0 : NatCert :=
  (.leaf [0x2601203e0225610f37042b49471f0436305e033d31094f0403676303])

private theorem ok_Table2_c13_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a4000828060c3086180008208 7 t_Table2_c13_0 = true := by
  decide

private def t_Table2_c13_1 : NatCert :=
  (.leaf [0x201a02635702671f02305e02])

private theorem ok_Table2_c13_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88408000000001000184000000 6 t_Table2_c13_1 = true := by
  decide

private def t_Table2_c13_2 : NatCert :=
  (.leaf [0x405e4c036763570308014f01])

private theorem ok_Table2_c13_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88408090010000000000000100 6 t_Table2_c13_2 = true := by
  decide

private def t_Table2_c13_3 : NatCert :=
  (.leaf [0x5e4c02403e026357025c0e02671f024f01])

private theorem ok_Table2_c13_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88508090014000000080004000 6 t_Table2_c13_3 = true := by
  decide

private def t_Table2_c13_4 : NatCert :=
  (.leaf [0x2c305403084402635702671f024f01])

private theorem ok_Table2_c13_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88009080100001100080000100 6 t_Table2_c13_4 = true := by
  decide

private def t_Table2_c13_5 : NatCert :=
  (.leaf [0x1a0130143203625e02635702671f024f01])

private theorem ok_Table2_c13_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c408080000005000084100000 6 t_Table2_c13_5 = true := by
  decide

private def t_Table2_c13_6 : NatCert :=
  (.leaf [0x305a2c54043e1a4462043208140e045e40224c04635702671f024f01])

private theorem ok_Table2_c13_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c449090114005100484104100 7 t_Table2_c13_6 = true := by
  decide

private def t_Table2_c13_7 : NatCert :=
  .branch 74 t_Table2_c13_5 t_Table2_c13_6

private theorem ok_Table2_c13_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c449094114005100484104100 7 t_Table2_c13_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8c408080000005100484104100)
    (m2 := 0x8c408080000005000084104100)
    (m3 := 0x8c408080000005000084100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_5 ok_Table2_c13_6

private def t_Table2_c13_8 : NatCert :=
  .branch 92 t_Table2_c13_4 t_Table2_c13_7

private theorem ok_Table2_c13_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c549094114005100484104100 7 t_Table2_c13_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88009080114005100484104100)
    (m2 := 0x88009080100001100484104100)
    (m3 := 0x88009080100001100080000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_4 ok_Table2_c13_7

private def t_Table2_c13_9 : NatCert :=
  .branch 38 t_Table2_c13_3 t_Table2_c13_8

private theorem ok_Table2_c13_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c549094114005104484104100 7 t_Table2_c13_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8c549094114000000080004100)
    (m2 := 0x8c508090014000000080004000)
    (m3 := 0x88508090014000000080004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_3 ok_Table2_c13_8

private def t_Table2_c13_10 : NatCert :=
  .branch 32 t_Table2_c13_2 t_Table2_c13_9

private theorem ok_Table2_c13_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c549094114005104584104100 7 t_Table2_c13_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8c549094114000000000000100)
    (m2 := 0x8c548090010000000000000100)
    (m3 := 0x88408090010000000000000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_2 ok_Table2_c13_9

private def t_Table2_c13_11 : NatCert :=
  .branch 80 t_Table2_c13_1 t_Table2_c13_10

private theorem ok_Table2_c13_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c549194114005104584104100 7 t_Table2_c13_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88408000000005104584104100)
    (m2 := 0x88408000000001000184104100)
    (m3 := 0x88408000000001000184000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_1 ok_Table2_c13_10

private def t_Table2_c13_12 : NatCert :=
  (.leaf [0x032b49031f0f6761043d09314f04475763034c5e02403e025c0e02])

private theorem ok_Table2_c13_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a50809281600208008000c208 7 t_Table2_c13_12 = true := by
  decide

private def t_Table2_c13_13 : NatCert :=
  (.leaf [0x032b49033d0f67610425310903475763031f2002305e02361a3803])

private theorem ok_Table2_c13_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a408002802143082184008208 7 t_Table2_c13_13 = true := by
  decide

private def t_Table2_c13_14 : NatCert :=
  (.leaf [0x3d1f61030f674903040925314f04634757035e4c02404402625c1403])

private theorem ok_Table2_c13_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e508092912002002080108208 7 t_Table2_c13_14 = true := by
  decide

private def t_Table2_c13_15 : NatCert :=
  (.leaf [0x0f6761031f09033104252b494f0457476303080e0230365e4c04])

private theorem ok_Table2_c13_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a40809280004308208000c308 7 t_Table2_c13_15 = true := by
  decide

private def t_Table2_c13_16 : NatCert :=
  (.leaf [0x3d61020f674903042b254f3104475763035e404c030908023801])

private theorem ok_Table2_c13_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a408092812102082000008308 7 t_Table2_c13_16 = true := by
  decide

private def t_Table2_c13_17 : NatCert :=
  (.leaf [0x1f0f6749043d2b3103040961254f044757630330083603544402])

private theorem ok_Table2_c13_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a009082902043082080008308 7 t_Table2_c13_17 = true := by
  decide

private def t_Table2_c13_18 : NatCert :=
  (.leaf [0x6749023d1f2b03046109254f04634757036244020f0e02384a2203])

private theorem ok_Table2_c13_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e00808690210008248000c208 7 t_Table2_c13_18 = true := by
  decide

private def t_Table2_c13_19 : NatCert :=
  (.leaf [0x4967030f045a444a5404381a6214040961254f045e404c220457476303, 0x1f3d312b040e36083204])

private theorem ok_Table2_c13_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e44909691214608248410c308 8 t_Table2_c13_19 = true := by
  decide

private def t_Table2_c13_20 : NatCert :=
  .branch 48 t_Table2_c13_18 t_Table2_c13_19

private theorem ok_Table2_c13_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e44909691214708248410c308 8 t_Table2_c13_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e44909690210008248410c308)
    (m2 := 0x8e00808690210008248000c208)
    (m3 := 0x8e00808690210008248000c208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_18 ok_Table2_c13_19

private def t_Table2_c13_21 : NatCert :=
  .branch 92 t_Table2_c13_17 t_Table2_c13_20

private theorem ok_Table2_c13_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54909691214708248410c308 8 t_Table2_c13_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a00908291214708248410c308)
    (m2 := 0x8a00908290204308248410c308)
    (m3 := 0x8a009082902043082080008308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_17 ok_Table2_c13_20

private def t_Table2_c13_22 : NatCert :=
  .branch 32 t_Table2_c13_16 t_Table2_c13_21

private theorem ok_Table2_c13_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54909691214708258410c308 8 t_Table2_c13_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e549096912142082000008308)
    (m2 := 0x8e548092812102082000008308)
    (m3 := 0x8a408092812102082000008308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_16 ok_Table2_c13_21

private def t_Table2_c13_23 : NatCert :=
  .branch 62 t_Table2_c13_15 t_Table2_c13_22

private theorem ok_Table2_c13_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54909691614708258410c308 8 t_Table2_c13_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e54909280004308258410c308)
    (m2 := 0x8a40809280004308208000c308)
    (m3 := 0x8a40809280004308208000c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_15 ok_Table2_c13_22

private def t_Table2_c13_24 : NatCert :=
  .branch 44 t_Table2_c13_14 t_Table2_c13_23

private theorem ok_Table2_c13_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54909691614718258410c308 8 t_Table2_c13_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e54909691200200208010c308)
    (m2 := 0x8e508092912002002080108208)
    (m3 := 0x8e508092912002002080108208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_14 ok_Table2_c13_23

private def t_Table2_c13_25 : NatCert :=
  .branch 80 t_Table2_c13_13 t_Table2_c13_24

private theorem ok_Table2_c13_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54919691614718258410c308 8 t_Table2_c13_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a40800280214718258410c308)
    (m2 := 0x8a40800280214308218410c308)
    (m3 := 0x8a408002802143082184008208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_13 ok_Table2_c13_24

private def t_Table2_c13_26 : NatCert :=
  .branch 38 t_Table2_c13_12 t_Table2_c13_25

private theorem ok_Table2_c13_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54919691614718658410c308 8 t_Table2_c13_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e54919691600208008000c308)
    (m2 := 0x8e50809281600208008000c208)
    (m3 := 0x8a50809281600208008000c208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_12 ok_Table2_c13_25

private def t_Table2_c13_27 : NatCert :=
  .branch 55 t_Table2_c13_11 t_Table2_c13_26

private theorem ok_Table2_c13_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e5491969161c718658410c308 8 t_Table2_c13_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e54919411400510458410c308)
    (m2 := 0x8c549194114005104584104100)
    (m3 := 0x8c549194114005104584104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_11 ok_Table2_c13_26

private def t_Table2_c13_28 : NatCert :=
  .branch 86 t_Table2_c13_0 t_Table2_c13_27

private theorem ok_Table2_c13_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54d1969161c718658410c308 8 t_Table2_c13_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a4000828161c718658410c308)
    (m2 := 0x8a4000828060c308618410c308)
    (m3 := 0x8a4000828060c3086180008208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c13_0 ok_Table2_c13_27

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_13`. -/
theorem Table2_104_chunk_13 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54d1969161c718658410c308 8 c = true :=
  ⟨t_Table2_c13_28, ok_Table2_c13_28⟩

private def t_Table2_c14_0 : NatCert :=
  (.leaf [0x5601653b5931043e5c02404c5e180463294753044f453f035f1d230704])

private theorem ok_Table2_c14_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x28d24890a1c802020821000080 7 t_Table2_c14_0 = true := by
  decide

private def t_Table2_c14_1 : NatCert :=
  (.leaf [0x1d23270363476553045f593107043b29453f045e1802302002361a3803])

private theorem ok_Table2_c14_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x28c20800a08943028925000080 7 t_Table2_c14_1 = true := by
  decide

private def t_Table2_c14_2 : NatCert :=
  (.leaf [0x1d232703633b453f0429654753045f4f31070422404c0362381a03])

private theorem ok_Table2_c14_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c800890a18902028c24000080 7 t_Table2_c14_2 = true := by
  decide

private def t_Table2_c14_3 : NatCert :=
  (.leaf [0x6365475304591d5f07044f3127030844023b45293f046214021a30543604])

private theorem ok_Table2_c14_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c821880b08843028024100180 7 t_Table2_c14_3 = true := by
  decide

private def t_Table2_c14_4 : NatCert :=
  (.leaf [0x1a54360330322c20045c383e1404564a084404404c185e04314f02072302])

private theorem ok_Table2_c14_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x505094114147100905100180 7 t_Table2_c14_4 = true := by
  decide

private def t_Table2_c14_5 : NatCert :=
  (.leaf [0x544a021a6202404c5e18041d3b5f070429233f0359654753044f452703])

private theorem ok_Table2_c14_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24c21894a18800028825000080 7 t_Table2_c14_5 = true := by
  decide

private def t_Table2_c14_6 : NatCert :=
  (.leaf [0x593b3103302002365e18031d235f07043e3f0229654753044f452703])

private theorem ok_Table2_c14_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20880a0c843028921000080 7 t_Table2_c14_6 = true := by
  decide

private def t_Table2_c14_7 : NatCert :=
  (.leaf [0x3b3107031d292327044f453f0365594753045f5e02404c4a03])

private theorem ok_Table2_c14_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20894a18802028820000080 7 t_Table2_c14_7 = true := by
  decide

private def t_Table2_c14_8 : NatCert :=
  (.leaf [0x5f4f3107041d2327033b29453f0465475953045e404c031808023801])

private theorem ok_Table2_c14_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20890a18902028821000180 7 t_Table2_c14_8 = true := by
  decide

private def t_Table2_c14_9 : NatCert :=
  (.leaf [0x405e4c18044f453f03385c1462043036082c0465475953041d29232704, 0x543e4a44043b5f310704])

private theorem ok_Table2_c14_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d21894b1c943128821100180 8 t_Table2_c14_9 = true := by
  decide

private def t_Table2_c14_10 : NatCert :=
  .branch 32 t_Table2_c14_8 t_Table2_c14_9

private theorem ok_Table2_c14_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d21894b1c943128921100180 8 t_Table2_c14_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d21894b1c942028821000180)
    (m2 := 0x24d20890a18902028821000180)
    (m3 := 0x20c20890a18902028821000180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_8 ok_Table2_c14_9

private def t_Table2_c14_11 : NatCert :=
  .branch 26 t_Table2_c14_7 t_Table2_c14_10

private theorem ok_Table2_c14_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d21894b1c943128925100180 8 t_Table2_c14_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d21894b1c943028820000080)
    (m2 := 0x24d21894a18802028820000080)
    (m3 := 0x20c20894a18802028820000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_7 ok_Table2_c14_10

private def t_Table2_c14_12 : NatCert :=
  .branch 86 t_Table2_c14_6 t_Table2_c14_11

private theorem ok_Table2_c14_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25894b1c943128925100180 8 t_Table2_c14_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c20880a1c943128925100180)
    (m2 := 0x20c20880a0c843028925100180)
    (m3 := 0x20c20880a0c843028921000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_6 ok_Table2_c14_11

private def t_Table2_c14_13 : NatCert :=
  .branch 50 t_Table2_c14_5 t_Table2_c14_12

private theorem ok_Table2_c14_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25894b1c947128925100180 8 t_Table2_c14_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25894a18800028825100180)
    (m2 := 0x24c21894a18800028825000080)
    (m3 := 0x24c21894a18800028825000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_5 ok_Table2_c14_12

private def t_Table2_c14_14 : NatCert :=
  .branch 99 t_Table2_c14_4 t_Table2_c14_13

private theorem ok_Table2_c14_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd25894b1c947128925100180 8 t_Table2_c14_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x505094b1c947128925100180)
    (m2 := 0x505094114147128925100180)
    (m3 := 0x505094114147100905100180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_4 ok_Table2_c14_13

private def t_Table2_c14_15 : NatCert :=
  .branch 34 t_Table2_c14_3 t_Table2_c14_14

private theorem ok_Table2_c14_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd25894b1c947128d25100180 8 t_Table2_c14_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2cd25894b1c943028024100180)
    (m2 := 0x2cd21880b08843028024100180)
    (m3 := 0x2c821880b08843028024100180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_3 ok_Table2_c14_14

private def t_Table2_c14_16 : NatCert :=
  .branch 90 t_Table2_c14_2 t_Table2_c14_15

private theorem ok_Table2_c14_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd65894b1c947128d25100180 8 t_Table2_c14_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c800890b1c947128d25100180)
    (m2 := 0x2c800890a18902028d25100180)
    (m3 := 0x2c800890a18902028c24000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_2 ok_Table2_c14_15

private def t_Table2_c14_17 : NatCert :=
  .branch 80 t_Table2_c14_1 t_Table2_c14_16

private theorem ok_Table2_c14_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd65994b1c947128d25100180 8 t_Table2_c14_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x28c20800a08947128d25100180)
    (m2 := 0x28c20800a08943028925100180)
    (m3 := 0x28c20800a08943028925000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_1 ok_Table2_c14_16

private def t_Table2_c14_18 : NatCert :=
  .branch 38 t_Table2_c14_0 t_Table2_c14_17

private theorem ok_Table2_c14_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd65994b1c94712cd25100180 8 t_Table2_c14_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2cd65994b1c802020821000180)
    (m2 := 0x2cd24890a1c802020821000080)
    (m3 := 0x28d24890a1c802020821000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c14_0 ok_Table2_c14_17

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_14`. -/
theorem Table2_104_chunk_14 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2cd65994b1c94712cd25100180 8 c = true :=
  ⟨t_Table2_c14_18, ok_Table2_c14_18⟩

private def t_Table2_c15_0 : NatCert :=
  (.leaf [0x44542638041a08360e043e201462042218404c044a490245111d03, 0x56502c5a04])

private theorem ok_Table2_c15_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4045116314140104525124100 7 t_Table2_c15_0 = true := by
  decide

private def t_Table2_c15_1 : NatCert :=
  (.leaf [0x633f4503291d2303110b0553045751616704621a1403185e3603])

private theorem ok_Table2_c15_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e408a00208040020825120820 7 t_Table2_c15_1 = true := by
  decide

private def t_Table2_c15_2 : NatCert :=
  (.leaf [0x450b291d044b110523045349025163676104185e02203626033f3e02])

private theorem ok_Table2_c15_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a400a0a20c040024921020820 7 t_Table2_c15_2 = true := by
  decide

private def t_Table2_c15_3 : NatCert :=
  (.leaf [0x5311050b04291d23033f454b49045763676104185e023801361a2003])

private theorem ok_Table2_c15_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a40880a208140020925020820 7 t_Table2_c15_3 = true := by
  decide

private def t_Table2_c15_4 : NatCert :=
  (.leaf [0x5129231d04110b53050457634561043f4b67490422404c035e5a02])

private theorem ok_Table2_c15_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a448a1a218000020c20020820 7 t_Table2_c15_4 = true := by
  decide

private def t_Table2_c15_5 : NatCert :=
  (.leaf [0x36382c03080e1814045a262044045c225e4c04626102545302571d02])

private theorem ok_Table2_c15_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6549810100140104521104100 7 t_Table2_c15_5 = true := by
  decide

private def t_Table2_c15_6 : NatCert :=
  (.leaf [0x514502571d231104290b0503636162034b6749035c4c224004140802])

private theorem ok_Table2_c15_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e10821a210000020c20120920 7 t_Table2_c15_6 = true := by
  decide

private def t_Table2_c15_7 : NatCert :=
  (.leaf [0x5a14025c203e22042638624404362c0e0804185e404c0449010b01])

private theorem ok_Table2_c15_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4540012114140104501104900 7 t_Table2_c15_7 = true := by
  decide

private def t_Table2_c15_8 : NatCert :=
  (.leaf [0x111d0245635161040b532905044b674903445a0214620208360e03])

private theorem ok_Table2_c15_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e040a0a300040020020124920 7 t_Table2_c15_8 = true := by
  decide

private def t_Table2_c15_9 : NatCert :=
  (.leaf [0x11050b5304291d230351456361044b6749034c5e02404402362c02])

private theorem ok_Table2_c15_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a400a1a310040120820020820 7 t_Table2_c15_9 = true := by
  decide

private def t_Table2_c15_10 : NatCert :=
  (.leaf [0x362c080e0418404c5e040b2905530411231d0363514561044b674903, 0x5a20442604625c383e04])

private theorem ok_Table2_c15_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e540a1a314140124921024920 8 t_Table2_c15_10 = true := by
  decide

private def t_Table2_c15_11 : NatCert :=
  .branch 20 t_Table2_c15_9 t_Table2_c15_10

private theorem ok_Table2_c15_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e540a1a314140124921124920 8 t_Table2_c15_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e540a1a314140120820020820)
    (m2 := 0x8e540a1a310040120820020820)
    (m3 := 0x8a400a1a310040120820020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_9 ok_Table2_c15_10

private def t_Table2_c15_12 : NatCert :=
  .branch 34 t_Table2_c15_8 t_Table2_c15_11

private theorem ok_Table2_c15_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e540a1a314140124d21124920 8 t_Table2_c15_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e540a1a314140020020124920)
    (m2 := 0x8e540a0a300040020020124920)
    (m3 := 0x8e040a0a300040020020124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_8 ok_Table2_c15_11

private def t_Table2_c15_13 : NatCert :=
  .branch 87 t_Table2_c15_7 t_Table2_c15_12

private theorem ok_Table2_c15_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e548a1a314140124d21124920 8 t_Table2_c15_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4540012114140124d21124920)
    (m2 := 0x4540012114140104521124920)
    (m3 := 0x4540012114140104501104900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_7 ok_Table2_c15_12

private def t_Table2_c15_14 : NatCert :=
  .branch 84 t_Table2_c15_6 t_Table2_c15_13

private theorem ok_Table2_c15_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e549a1a314140124d21124920 8 t_Table2_c15_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e10821a214140124d21124920)
    (m2 := 0x8e10821a210000020c21124920)
    (m3 := 0x8e10821a210000020c20120920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_6 ok_Table2_c15_13

private def t_Table2_c15_15 : NatCert :=
  .branch 63 t_Table2_c15_5 t_Table2_c15_14

private theorem ok_Table2_c15_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e549a1a31c140124d21124920 8 t_Table2_c15_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e549810100140124d21124920)
    (m2 := 0x6549810100140104521104120)
    (m3 := 0x6549810100140104521104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_5 ok_Table2_c15_14

private def t_Table2_c15_16 : NatCert :=
  .branch 26 t_Table2_c15_4 t_Table2_c15_15

private theorem ok_Table2_c15_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e549a1a31c140124d25124920 8 t_Table2_c15_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e549a1a31c140020c20020820)
    (m2 := 0x8e549a1a218000020c20020820)
    (m3 := 0x8a448a1a218000020c20020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_4 ok_Table2_c15_15

private def t_Table2_c15_17 : NatCert :=
  .branch 80 t_Table2_c15_3 t_Table2_c15_16

private theorem ok_Table2_c15_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e549b1a31c140124d25124920 8 t_Table2_c15_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a40880a208140124d25124920)
    (m2 := 0x8a40880a208140020925124920)
    (m3 := 0x8a40880a208140020925020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_3 ok_Table2_c15_16

private def t_Table2_c15_18 : NatCert :=
  .branch 86 t_Table2_c15_2 t_Table2_c15_17

private theorem ok_Table2_c15_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54db1a31c140124d25124920 8 t_Table2_c15_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a400a0a21c140124d25124920)
    (m2 := 0x8a400a0a20c040024925124920)
    (m3 := 0x8a400a0a20c040024921020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_2 ok_Table2_c15_17

private def t_Table2_c15_19 : NatCert :=
  .branch 74 t_Table2_c15_1 t_Table2_c15_18

private theorem ok_Table2_c15_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e54db1e31c140124d25124920 8 t_Table2_c15_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e408a00208040124d25124920)
    (m2 := 0x8e408a00208040020825124920)
    (m3 := 0x8e408a00208040020825120820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_1 ok_Table2_c15_18

private def t_Table2_c15_20 : NatCert :=
  .branch 93 t_Table2_c15_0 t_Table2_c15_19

private theorem ok_Table2_c15_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e74db1e31c140124d25124920 8 t_Table2_c15_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x404511631c140124d25124920)
    (m2 := 0x4045116314140104d25124920)
    (m3 := 0x4045116314140104525124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c15_0 ok_Table2_c15_19

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_15`. -/
theorem Table2_104_chunk_15 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e74db1e31c140124d25124920 8 c = true :=
  ⟨t_Table2_c15_20, ok_Table2_c15_20⟩

private def t_Table2_c16_0 : NatCert :=
  (.leaf [0x0367023d094f03492b253704153f5d05046162025c4c40220414320803])

private theorem ok_Table2_c16_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8630009201a084082400300328 7 t_Table2_c16_0 = true := by
  decide

private def t_Table2_c16_1 : NatCert :=
  (.leaf [0x0367023d492b5304155d3f050437250961045e1802302002361a3803])

private theorem ok_Table2_c16_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8260080200a1c1082105200228 7 t_Table2_c16_1 = true := by
  decide

private def t_Table2_c16_2 : NatCert :=
  (.leaf [0x3d094f03492b3753042567610315033f05042c300236180208264403])

private theorem ok_Table2_c16_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8200088210a0c1186001200328 7 t_Table2_c16_2 = true := by
  decide

private def t_Table2_c16_3 : NatCert :=
  (.leaf [0x153d3f0349672b03044f2561090453055d0344013e621403564a2203])

private theorem ok_Table2_c16_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8620488610e000082400300228 7 t_Table2_c16_3 = true := by
  decide

private def t_Table2_c16_4 : NatCert :=
  (.leaf [0x3d534f03492b67030425376109043f5d05034c5e02222c02404a4403])

private theorem ok_Table2_c16_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8260089611a080182400000228 7 t_Table2_c16_4 = true := by
  decide

private def t_Table2_c16_5 : NatCert :=
  (.leaf [0x61094f033d670303252b533704153f5d05045e62021a1802303202])

private theorem ok_Table2_c16_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8660088000a085082005200228 7 t_Table2_c16_5 = true := by
  decide

private def t_Table2_c16_6 : NatCert :=
  (.leaf [0x3d154f033f490367046109253704535d0503405e4c1804624402])

private theorem ok_Table2_c16_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8660089211a080002001200228 7 t_Table2_c16_6 = true := by
  decide

private def t_Table2_c16_7 : NatCert :=
  (.leaf [0x220108305a031a44206204185e4c40045632380e042625025d0502])

private theorem ok_Table2_c16_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4644010110105006505004120 7 t_Table2_c16_7 = true := by
  decide

private def t_Table2_c16_8 : NatCert :=
  (.leaf [0x153f4f034967032b042509376104535d05035e40224c045a3202])

private theorem ok_Table2_c16_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x82640892018084082400200228 7 t_Table2_c16_8 = true := by
  decide

private def t_Table2_c16_9 : NatCert :=
  (.leaf [0x670302492b4f53042509613704153f5d05045a3002446202080e02])

private theorem ok_Table2_c16_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x86240882108081082000204328 7 t_Table2_c16_9 = true := by
  decide

private def t_Table2_c16_10 : NatCert :=
  (.leaf [0x492b0367044462383e04254f0961043208560e04405e184c04153f5d0504, 0x5337025a26203004])

private theorem ok_Table2_c16_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489211c185086101204328 8 t_Table2_c16_10 = true := by
  decide

private def t_Table2_c16_11 : NatCert :=
  .branch 34 t_Table2_c16_9 t_Table2_c16_10

private theorem ok_Table2_c16_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489211c185086501204328 8 t_Table2_c16_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8664489211c181082000204328)
    (m2 := 0x86640882108081082000204328)
    (m3 := 0x86240882108081082000204328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_9 ok_Table2_c16_10

private def t_Table2_c16_12 : NatCert :=
  .branch 26 t_Table2_c16_8 t_Table2_c16_11

private theorem ok_Table2_c16_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489211c185086505204328 8 t_Table2_c16_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8664489211c185082400200228)
    (m2 := 0x86644892018084082400200228)
    (m3 := 0x82640892018084082400200228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_8 ok_Table2_c16_11

private def t_Table2_c16_13 : NatCert :=
  .branch 61 t_Table2_c16_7 t_Table2_c16_12

private theorem ok_Table2_c16_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489211e185086505204328 8 t_Table2_c16_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x86644810110105006505204328)
    (m2 := 0x4644010110105006505004128)
    (m3 := 0x4644010110105006505004120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_7 ok_Table2_c16_12

private def t_Table2_c16_14 : NatCert :=
  .branch 44 t_Table2_c16_6 t_Table2_c16_13

private theorem ok_Table2_c16_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489211e185186505204328 8 t_Table2_c16_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8664489211a080002001204328)
    (m2 := 0x8660089211a080002001200228)
    (m3 := 0x8660089211a080002001200228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_6 ok_Table2_c16_13

private def t_Table2_c16_15 : NatCert :=
  .branch 74 t_Table2_c16_5 t_Table2_c16_14

private theorem ok_Table2_c16_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489611e185186505204328 8 t_Table2_c16_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8660088000a085186505204328)
    (m2 := 0x8660088000a085082005204328)
    (m3 := 0x8660088000a085082005200228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_5 ok_Table2_c16_14

private def t_Table2_c16_16 : NatCert :=
  .branch 20 t_Table2_c16_4 t_Table2_c16_15

private theorem ok_Table2_c16_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489611e185186505304328 8 t_Table2_c16_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8664489611e185182400000228)
    (m2 := 0x8664489611a080182400000228)
    (m3 := 0x8260089611a080182400000228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_4 ok_Table2_c16_15

private def t_Table2_c16_17 : NatCert :=
  .branch 54 t_Table2_c16_3 t_Table2_c16_16

private theorem ok_Table2_c16_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8664489611e1c5186505304328 8 t_Table2_c16_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8664489610e000082505304328)
    (m2 := 0x8620488610e000082400300228)
    (m3 := 0x8620488610e000082400300228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_3 ok_Table2_c16_16

private def t_Table2_c16_18 : NatCert :=
  .branch 92 t_Table2_c16_2 t_Table2_c16_17

private theorem ok_Table2_c16_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8674489611e1c5186505304328 8 t_Table2_c16_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200088211e1c5186505304328)
    (m2 := 0x8200088210a0c1186505304328)
    (m3 := 0x8200088210a0c1186001200328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_2 ok_Table2_c16_17

private def t_Table2_c16_19 : NatCert :=
  .branch 80 t_Table2_c16_1 t_Table2_c16_18

private theorem ok_Table2_c16_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8674499611e1c5186505304328 8 t_Table2_c16_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8260080200a1c5186505304328)
    (m2 := 0x8260080200a1c1082105304328)
    (m3 := 0x8260080200a1c1082105200228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_1 ok_Table2_c16_18

private def t_Table2_c16_20 : NatCert :=
  .branch 84 t_Table2_c16_0 t_Table2_c16_19

private theorem ok_Table2_c16_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8674599611e1c5186505304328 8 t_Table2_c16_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8630009201e1c5186505304328)
    (m2 := 0x8630009201a084082405304328)
    (m3 := 0x8630009201a084082400300328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c16_0 ok_Table2_c16_19

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_16`. -/
theorem Table2_104_chunk_16 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8674599611e1c5186505304328 8 c = true :=
  ⟨t_Table2_c16_20, ok_Table2_c16_20⟩

private def t_Table2_c17_0 : NatCert :=
  (.leaf [0x515d5703333f23050445110b63044b4a02224c405e04505a320309611303])

private theorem ok_Table2_c17_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa64831c21800c000c000a0a20 7 t_Table2_c17_0 = true := by
  decide

private def t_Table2_c17_1 : NatCert :=
  (.leaf [0x3f5d4b030b33050904514561630411231303302602365e1803203e02])

private theorem ok_Table2_c17_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa60020820c0490049010a0a20 7 t_Table2_c17_1 = true := by
  decide

private def t_Table2_c17_2 : NatCert :=
  (.leaf [0x45094b033f330b050451576163043001082644031123130336541803])

private theorem ok_Table2_c17_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0092083080490048010a0b20 7 t_Table2_c17_2 = true := by
  decide

private def t_Table2_c17_3 : NatCert :=
  (.leaf [0x514b57035d33052304450b116304096113034c5e023f403e03180e02])

private theorem ok_Table2_c17_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa60821821c0080008010a4a20 7 t_Table2_c17_3 = true := by
  decide

private def t_Table2_c17_4 : NatCert :=
  (.leaf [0x5161024b3f5d23045733050904450b1163046244023e504a2204131402])

private theorem ok_Table2_c17_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe20830c30c008000c001a0a20 7 t_Table2_c17_4 = true := by
  decide

private def t_Table2_c17_5 : NatCert :=
  (.leaf [0x5d57023351450b043f1105230409130263616203143032035e1802])

private theorem ok_Table2_c17_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe60820020800d0008011a0a20 7 t_Table2_c17_5 = true := by
  decide

private def t_Table2_c17_6 : NatCert :=
  (.leaf [0x5d3f4b0333050b09045745616304112313035e18023020023801])

private theorem ok_Table2_c17_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6080082081090009010a0a20 7 t_Table2_c17_6 = true := by
  decide

private def t_Table2_c17_7 : NatCert :=
  (.leaf [0x325a0830042044620354380e03185e224c0414130209615703])

private theorem ok_Table2_c17_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6449010100105000501184300 7 t_Table2_c17_7 = true := by
  decide

private def t_Table2_c17_8 : NatCert :=
  (.leaf [0x5d01574b51450409050b0361636203112313034c40025e185403])

private theorem ok_Table2_c17_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe6092182100000008010a0a20 7 t_Table2_c17_8 = true := by
  decide

private def t_Table2_c17_9 : NatCert :=
  (.leaf [0x4462383e0461455163045d0b330504225e404c041418080e0423111303, 0x57094b0354305a2004])

private theorem ok_Table2_c17_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649218314109000d011a4b20 8 t_Table2_c17_9 = true := by
  decide

private def t_Table2_c17_10 : NatCert :=
  .branch 50 t_Table2_c17_8 t_Table2_c17_9

private theorem ok_Table2_c17_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64921831410d000d011a4b20 8 t_Table2_c17_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe6492182100000008011a4b20)
    (m2 := 0xe6092182100000008010a0a20)
    (m3 := 0xe6092182100000008010a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_8 ok_Table2_c17_9

private def t_Table2_c17_11 : NatCert :=
  .branch 63 t_Table2_c17_7 t_Table2_c17_10

private theorem ok_Table2_c17_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64921831c10d000d011a4b20 8 t_Table2_c17_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe649010100105000d011a4b20)
    (m2 := 0x6449010100105000501184320)
    (m3 := 0x6449010100105000501184300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_7 ok_Table2_c17_10

private def t_Table2_c17_12 : NatCert :=
  .branch 80 t_Table2_c17_6 t_Table2_c17_11

private theorem ok_Table2_c17_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64931831c10d000d011a4b20 8 t_Table2_c17_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa60800820810d000d011a4b20)
    (m2 := 0xa6080082081090009011a4b20)
    (m3 := 0xa6080082081090009010a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_6 ok_Table2_c17_11

private def t_Table2_c17_13 : NatCert :=
  .branch 74 t_Table2_c17_5 t_Table2_c17_12

private theorem ok_Table2_c17_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64931c31c10d000d011a4b20 8 t_Table2_c17_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe60820020800d000d011a4b20)
    (m2 := 0xe60820020800d0008011a4b20)
    (m3 := 0xe60820020800d0008011a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_5 ok_Table2_c17_12

private def t_Table2_c17_14 : NatCert :=
  .branch 54 t_Table2_c17_4 t_Table2_c17_13

private theorem ok_Table2_c17_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64931c31c14d000d011a4b20 8 t_Table2_c17_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe64931c30c008000d011a4b20)
    (m2 := 0xe20830c30c008000c001a0a20)
    (m3 := 0xe20830c30c008000c001a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_4 ok_Table2_c17_13

private def t_Table2_c17_15 : NatCert :=
  .branch 38 t_Table2_c17_3 t_Table2_c17_14

private theorem ok_Table2_c17_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe64931c31c14d004d011a4b20 8 t_Table2_c17_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe64931c31c0080008010a4b20)
    (m2 := 0xe60821821c0080008010a4a20)
    (m3 := 0xa60821821c0080008010a4a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_3 ok_Table2_c17_14

private def t_Table2_c17_16 : NatCert :=
  .branch 92 t_Table2_c17_2 t_Table2_c17_15

private theorem ok_Table2_c17_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74931c31c14d004d011a4b20 8 t_Table2_c17_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa00920831c14d004d011a4b20)
    (m2 := 0xa009208308049004d011a4b20)
    (m3 := 0xa0092083080490048010a0b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_2 ok_Table2_c17_15

private def t_Table2_c17_17 : NatCert :=
  .branch 86 t_Table2_c17_1 t_Table2_c17_16

private theorem ok_Table2_c17_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74d31c31c14d004d011a4b20 8 t_Table2_c17_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa60020821c14d004d011a4b20)
    (m2 := 0xa60020820c0490049011a4b20)
    (m3 := 0xa60020820c0490049010a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_1 ok_Table2_c17_16

private def t_Table2_c17_18 : NatCert :=
  .branch 26 t_Table2_c17_0 t_Table2_c17_17

private theorem ok_Table2_c17_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74d31c31c14d004d051a4b20 8 t_Table2_c17_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe74d31c31c14d000c000a0a20)
    (m2 := 0xe74d31c21800c000c000a0a20)
    (m3 := 0xa64831c21800c000c000a0a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c17_0 ok_Table2_c17_17

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_17`. -/
theorem Table2_104_chunk_17 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74d31c31c14d004d051a4b20 8 c = true :=
  ⟨t_Table2_c17_18, ok_Table2_c17_18⟩

private def t_Table2_c18_0 : NatCert :=
  (.leaf [0x0d014959251f041365373d045f5e02224a4c4004071105035a3202])

private theorem ok_Table2_c18_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c600160120840024800a20a0 7 t_Table2_c18_0 = true := by
  decide

private def t_Table2_c18_1 : NatCert :=
  (.leaf [0x370d0249255f070413651f3d04111b050362014c224003380e02])

private theorem ok_Table2_c18_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x248000120121800024880a60a0 7 t_Table2_c18_1 = true := by
  decide

private def t_Table2_c18_2 : NatCert :=
  (.leaf [0x072502495f370d041359653d045e4c4003111b0503180802563802])

private theorem ok_Table2_c18_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c240120121800020090a21a0 7 t_Table2_c18_2 = true := by
  decide

private def t_Table2_c18_3 : NatCert :=
  (.leaf [0x0d1f02495f59070465133d37045e4c18030e5602111b05035c403e03])

private theorem ok_Table2_c18_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20d240120160800000890a60a0 7 t_Table2_c18_3 = true := by
  decide

private def t_Table2_c18_4 : NatCert :=
  (.leaf [0x59250249075f0d04131f653d045e184c4004111b0503300802])

private theorem ok_Table2_c18_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c200120120010020890a21a0 7 t_Table2_c18_4 = true := by
  decide

private def t_Table2_c18_5 : NatCert :=
  (.leaf [0x490d1f030759255f041365373d04083202111b05030e2c5403146202])

private theorem ok_Table2_c18_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x248210020020841020881a61a0 7 t_Table2_c18_5 = true := by
  decide

private def t_Table2_c18_6 : NatCert :=
  (.leaf [0x376502495f070d045913251f04111b05031801365e30033d3e02])

private theorem ok_Table2_c18_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c200020060c10020890a20a0 7 t_Table2_c18_6 = true := by
  decide

private def t_Table2_c18_7 : NatCert :=
  (.leaf [0x0e145c03495f072504362c30035e4c221804651f593d04111b0503, 0x13370d03])

private theorem ok_Table2_c18_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20d200120020c11024891a60a0 7 t_Table2_c18_7 = true := by
  decide

private def t_Table2_c18_8 : NatCert :=
  (.leaf [0x495f07250408363230045e4c221804651f593d043e145c6204111b0503, 0x0e2c544a0413370d03])

private theorem ok_Table2_c18_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d210160060c51024891a61a0 8 t_Table2_c18_8 = true := by
  decide

private def t_Table2_c18_9 : NatCert :=
  .branch 68 t_Table2_c18_7 t_Table2_c18_8

private theorem ok_Table2_c18_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d210161060c51024891a61a0 8 t_Table2_c18_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d200120020c11024891a61a0)
    (m2 := 0x20d200120020c11024891a61a0)
    (m3 := 0x20d200120020c11024891a60a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_7 ok_Table2_c18_8

private def t_Table2_c18_10 : NatCert :=
  .branch 86 t_Table2_c18_6 t_Table2_c18_9

private theorem ok_Table2_c18_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d250161060c51024891a61a0 8 t_Table2_c18_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c200020060c51024891a61a0)
    (m2 := 0x20c200020060c10020891a61a0)
    (m3 := 0x20c200020060c10020890a20a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_6 ok_Table2_c18_9

private def t_Table2_c18_11 : NatCert :=
  .branch 64 t_Table2_c18_5 t_Table2_c18_10

private theorem ok_Table2_c18_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d250161160c51024891a61a0 8 t_Table2_c18_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d250020020841024891a61a0)
    (m2 := 0x248210020020841020881a61a0)
    (m3 := 0x248210020020841020881a61a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_5 ok_Table2_c18_10

private def t_Table2_c18_12 : NatCert :=
  .branch 56 t_Table2_c18_4 t_Table2_c18_11

private theorem ok_Table2_c18_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d250161161c51024891a61a0 8 t_Table2_c18_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d250120120010024891a61a0)
    (m2 := 0x20c200120120010020890a21a0)
    (m3 := 0x20c200120120010020890a21a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_4 ok_Table2_c18_11

private def t_Table2_c18_13 : NatCert :=
  .branch 38 t_Table2_c18_3 t_Table2_c18_12

private theorem ok_Table2_c18_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d250161161c51064891a61a0 8 t_Table2_c18_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d250161160800000890a61a0)
    (m2 := 0x24d240120160800000890a60a0)
    (m3 := 0x20d240120160800000890a60a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_3 ok_Table2_c18_12

private def t_Table2_c18_14 : NatCert :=
  .branch 32 t_Table2_c18_2 t_Table2_c18_13

private theorem ok_Table2_c18_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d250161161c51065891a61a0 8 t_Table2_c18_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d250161161c00020090a21a0)
    (m2 := 0x24d240120121800020090a21a0)
    (m3 := 0x20c240120121800020090a21a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_2 ok_Table2_c18_13

private def t_Table2_c18_15 : NatCert :=
  .branch 90 t_Table2_c18_1 t_Table2_c18_14

private theorem ok_Table2_c18_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d650161161c51065891a61a0 8 t_Table2_c18_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x248000121161c51065891a61a0)
    (m2 := 0x248000120121800025891a61a0)
    (m3 := 0x248000120121800024880a60a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_1 ok_Table2_c18_14

private def t_Table2_c18_16 : NatCert :=
  .branch 26 t_Table2_c18_0 t_Table2_c18_15

private theorem ok_Table2_c18_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d650161161c510658d1a61a0 8 t_Table2_c18_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d650161161c50024800a20a0)
    (m2 := 0x24d650160120840024800a20a0)
    (m3 := 0x20c600160120840024800a20a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c18_0 ok_Table2_c18_15

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_18`. -/
theorem Table2_104_chunk_18 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d650161161c510658d1a61a0 8 c = true :=
  ⟨t_Table2_c18_16, ok_Table2_c18_16⟩

end ForbiddenDifferences
