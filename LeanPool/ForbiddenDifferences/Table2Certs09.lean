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
# Branch-and-Bound Certificates for Table2 (Part 9)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c29_0 : NatCert :=
  (.leaf [0x302c0235291703256d0236187c03082644031f3d02])

private theorem ok_Table2_c29_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10002000000000102061126081800100 8 t_Table2_c29_0 = true := by
  decide

private def t_Table2_c29_1 : NatCert :=
  (.leaf [0x7b6f023601742c0218170215096d033d47027c760208264403])

private theorem ok_Table2_c29_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1850a000000000902040104001a00300 8 t_Table2_c29_1 = true := by
  decide

private def t_Table2_c29_2 : NatCert :=
  (.leaf [0x742c023076023d01054d0215096d0308264403187c02811d02])

private theorem ok_Table2_c29_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210502000000020102001104021200320 8 t_Table2_c29_2 = true := by
  decide

private def t_Table2_c29_3 : NatCert :=
  (.leaf [0x303602256d021f093d032c74024d47630326084403767c02])

private theorem ok_Table2_c29_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10502008000020902041106080000300 8 t_Table2_c29_3 = true := by
  decide

private def t_Table2_c29_4 : NatCert :=
  (.leaf [0x302c02096d1503747602367c1803336f1d0308264403])

private theorem ok_Table2_c29_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1050a000000000100049104021200300 8 t_Table2_c29_4 = true := by
  decide

private def t_Table2_c29_5 : NatCert :=
  (.leaf [0x2c300209696d03747602367c18033d410215110208264403])

private theorem ok_Table2_c29_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10502200000000122041104001220300 8 t_Table2_c29_5 = true := by
  decide

private def t_Table2_c29_6 : NatCert :=
  (.leaf [0x2c3002257702747602691102096d153304367c180308264403])

private theorem ok_Table2_c29_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10d02200000000100049106001220300 8 t_Table2_c29_6 = true := by
  decide

private def t_Table2_c29_7 : NatCert :=
  (.leaf [0x41692305041509256d04773b1f3d04302c02747602367c180308264403, 0x6f330b7b04111d638104])

private theorem ok_Table2_c29_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000001228491068a1220b20 9 t_Table2_c29_7 = true := by
  decide

private def t_Table2_c29_8 : NatCert :=
  .branch 71 t_Table2_c29_6 t_Table2_c29_7

private theorem ok_Table2_c29_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000009228491068a1220b20 9 t_Table2_c29_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a2080000001000491068a1220b20)
    (m2 := 0x210d02200000000100049106001220b20)
    (m3 := 0x10d02200000000100049106001220300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_6 ok_Table2_c29_7

private def t_Table2_c29_9 : NatCert :=
  .branch 41 t_Table2_c29_5 t_Table2_c29_8

private theorem ok_Table2_c29_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000009228491268a1220b20 9 t_Table2_c29_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a208000000922041104001220b20)
    (m2 := 0x218d0a208000000122041104001220300)
    (m3 := 0x10502200000000122041104001220300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_5 ok_Table2_c29_8

private def t_Table2_c29_10 : NatCert :=
  .branch 77 t_Table2_c29_4 t_Table2_c29_9

private theorem ok_Table2_c29_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000209228491268a1220b20 9 t_Table2_c29_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a2080000001000491268a1220b20)
    (m2 := 0x1050a000000000100049104021220b20)
    (m3 := 0x1050a000000000100049104021200300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_4 ok_Table2_c29_9

private def t_Table2_c29_11 : NatCert :=
  .branch 23 t_Table2_c29_3 t_Table2_c29_10

private theorem ok_Table2_c29_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000209228491268a1a20b20 9 t_Table2_c29_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a208000020922849106080000300)
    (m2 := 0x218d0a208000020902041106080000300)
    (m3 := 0x218d02008000020902041106080000300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_3 ok_Table2_c29_10

private def t_Table2_c29_12 : NatCert :=
  .branch 53 t_Table2_c29_2 t_Table2_c29_11

private theorem ok_Table2_c29_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000209228691268a1a20b20 9 t_Table2_c29_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a2080000201020011040a1a20b20)
    (m2 := 0x218d0a000000020102001104021200320)
    (m3 := 0x210502000000020102001104021200320) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_2 ok_Table2_c29_11

private def t_Table2_c29_13 : NatCert :=
  .branch 47 t_Table2_c29_1 t_Table2_c29_12

private theorem ok_Table2_c29_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218d0a2080000209228699268a1a20b20 9 t_Table2_c29_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218d0a208000020902040104001a20b20)
    (m2 := 0x218d0a200000000902040104001a00300)
    (m3 := 0x1850a000000000902040104001a00300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_1 ok_Table2_c29_12

private def t_Table2_c29_14 : NatCert :=
  .branch 117 t_Table2_c29_0 t_Table2_c29_13

private theorem ok_Table2_c29_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218f0a2080000209228699268a1a20b20 9 t_Table2_c29_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x100020000000209228699268a1a20b20)
    (m2 := 0x100020000000001028699268a1a20b20)
    (m3 := 0x10002000000000102061126081a20b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_0 ok_Table2_c29_13

private def t_Table2_c29_15 : NatCert :=
  (.leaf [0x5a016f7b1703201a3e44043d470215096d0336187c03])

private theorem ok_Table2_c29_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1800a000040000906040000105a00200 8 t_Table2_c29_15 = true := by
  decide

private def t_Table2_c29_16 : NatCert :=
  (.leaf [0x5a3002201a3e440415096d036911023d410236187c03])

private theorem ok_Table2_c29_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10002200040000126041000105220200 8 t_Table2_c29_16 = true := by
  decide

private def t_Table2_c29_17 : NatCert :=
  (.leaf [0x3d015a3e44034d0502201a300315096d03811d02187c02])

private theorem ok_Table2_c29_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210002000040020106001000125200220 8 t_Table2_c29_17 = true := by
  decide

private def t_Table2_c29_18 : NatCert :=
  (.leaf [
    0x4781631d044d3b773d041f096d25045a3002201a3e440436187c03,
    0x170b1115046f7b4169045d05233304])

private theorem ok_Table2_c29_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21880a2082400209268490029a5a20a20 9 t_Table2_c29_18 = true := by
  decide

private def t_Table2_c29_19 : NatCert :=
  .branch 53 t_Table2_c29_17 t_Table2_c29_18

private theorem ok_Table2_c29_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21880a2082400209268690029a5a20a20 9 t_Table2_c29_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21880a2082400201060010001a5a20a20)
    (m2 := 0x21880a000040020106001000125200220)
    (m3 := 0x210002000040020106001000125200220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_17 ok_Table2_c29_18

private def t_Table2_c29_20 : NatCert :=
  .branch 41 t_Table2_c29_16 t_Table2_c29_19

private theorem ok_Table2_c29_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21880a2082400209268690229a5a20a20 9 t_Table2_c29_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21880a208240020926041000105220a20)
    (m2 := 0x21880a208040000126041000105220200)
    (m3 := 0x10002200040000126041000105220200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_16 ok_Table2_c29_19

private def t_Table2_c29_21 : NatCert :=
  .branch 47 t_Table2_c29_15 t_Table2_c29_20

private theorem ok_Table2_c29_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21880a2082400209268698229a5a20a20 9 t_Table2_c29_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21880a208240020906040000105a20a20)
    (m2 := 0x21880a200040000906040000105a00200)
    (m3 := 0x1800a000040000906040000105a00200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_15 ok_Table2_c29_20

private def t_Table2_c29_22 : NatCert :=
  (.leaf [0x751d11033b25021f093d038001382c1a03224c4003])

private theorem ok_Table2_c29_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1002000000000100129001024a4020200 8 t_Table2_c29_22 = true := by
  decide

private def t_Table2_c29_23 : NatCert :=
  (.leaf [0x8001224c405e04381a2c0329351703256d021f3d02])

private theorem ok_Table2_c29_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100002000400010012120122484800000 8 t_Table2_c29_23 = true := by
  decide

private def t_Table2_c29_24 : NatCert :=
  (.leaf [
    0x17416905041509256d043b471f3d048180024c22405e04381a2c03,
    0x4d2f1123040b6f631d042933357b04])

private theorem ok_Table2_c29_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30800a208400030832928922ca4a20a20 9 t_Table2_c29_24 = true := by
  decide

private def t_Table2_c29_25 : NatCert :=
  .branch 117 t_Table2_c29_23 t_Table2_c29_24

private theorem ok_Table2_c29_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30820a208400030832928922ca4a20a20 9 t_Table2_c29_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x100002000400030832928922ca4a20a20)
    (m2 := 0x100002000400010012928922ca4a20a20)
    (m3 := 0x100002000400010012120122484a20a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_23 ok_Table2_c29_24

private def t_Table2_c29_26 : NatCert :=
  .branch 93 t_Table2_c29_22 t_Table2_c29_25

private theorem ok_Table2_c29_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30820a208600030832928922ca4a20a20 9 t_Table2_c29_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x308200000000010832928922ca4a20a20)
    (m2 := 0x100200000000010012900102ca4a20a20)
    (m3 := 0x1002000000000100129001024a4020200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_22 ok_Table2_c29_25

private def t_Table2_c29_27 : NatCert :=
  (.leaf [0x09156d0340185e031d01500802336f1735047c76027a3802])

private theorem ok_Table2_c29_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1440a000400100010128000021a00300 8 t_Table2_c29_27 = true := by
  decide

private def t_Table2_c29_28 : NatCert :=
  (.leaf [0x40013e2238035e62021d017a807c76046d1502336f173504])

private theorem ok_Table2_c29_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440a004400000014128000420a00000 8 t_Table2_c29_28 = true := by
  decide

private def t_Table2_c29_29 : NatCert :=
  (.leaf [0x181a02145a3003383e22037c7602363502171d0233150903])

private theorem ok_Table2_c29_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10400000040000004169000425b00200 8 t_Table2_c29_29 = true := by
  decide

private def t_Table2_c29_30 : NatCert :=
  (.leaf [
    0x38724a0e0440225e18047a807c7604156d0903363502336f171d04,
    0x3e2c3250041a4468620414265a3004])

private theorem ok_Table2_c29_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444a10444010411416d104425b04200 9 t_Table2_c29_30 = true := by
  decide

private def t_Table2_c29_31 : NatCert :=
  .branch 110 t_Table2_c29_29 t_Table2_c29_30

private theorem ok_Table2_c29_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444e10444010411416d104425b04200 9 t_Table2_c29_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1040000004010411416d104425b04200)
    (m2 := 0x1040000004000000416d104425b04200)
    (m3 := 0x10400000040000004169000425b04200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_29 ok_Table2_c29_30

private def t_Table2_c29_32 : NatCert :=
  .branch 8 t_Table2_c29_28 t_Table2_c29_31

private theorem ok_Table2_c29_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444e10444010411416d104425b04300 9 t_Table2_c29_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11444e10444010411416d104420a00000)
    (m2 := 0x11444e104440104114128000420a00000)
    (m3 := 0x11444e104400000014128000420a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_28 ok_Table2_c29_31

private def t_Table2_c29_33 : NatCert :=
  .branch 32 t_Table2_c29_27 t_Table2_c29_32

private theorem ok_Table2_c29_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444e10444010411416d104525b04300 9 t_Table2_c29_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11444e104440104114168000021a00300)
    (m2 := 0x11444e104440100010128000021a00300)
    (m3 := 0x11440a000400100010128000021a00300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_27 ok_Table2_c29_32

private def t_Table2_c29_34 : NatCert :=
  (.leaf [0x4c7602407c1803772502500802093d02753b111d047a3802])

private theorem ok_Table2_c29_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14e00000000110012900002021020300 8 t_Table2_c29_34 = true := by
  decide

private def t_Table2_c29_35 : NatCert :=
  (.leaf [0x7c017677027a803e034c401803753b111d04720e023d1f0903])

private theorem ok_Table2_c29_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e400000000100168000000a1024200 8 t_Table2_c29_35 = true := by
  decide

private def t_Table2_c29_36 : NatCert :=
  (.leaf [0x77011801364c3003753b1d11041f092503767c02080e6e03])

private theorem ok_Table2_c29_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10e040000000100008410020a1024300 8 t_Table2_c29_36 = true := by
  decide

private def t_Table2_c29_37 : NatCert :=
  (.leaf [0x4c76027725021f3d09037c18023b751d110480621403404402])

private theorem ok_Table2_c29_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110e000040000101128000020a1120200 8 t_Table2_c29_37 = true := by
  decide

private def t_Table2_c29_38 : NatCert :=
  (.leaf [
    0x0836301a044c401822047a80767c047725021f093d033b751d1104,
    0x325a501404724a0e3804446e686204])

private theorem ok_Table2_c29_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e441040401141129450024a5124300 9 t_Table2_c29_38 = true := by
  decide

private def t_Table2_c29_39 : NatCert :=
  .branch 44 t_Table2_c29_37 t_Table2_c29_38

private theorem ok_Table2_c29_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e441040401141129451024a5124300 9 t_Table2_c29_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114e441040401141128000020a1124300)
    (m2 := 0x114e441040000101128000020a1120200)
    (m3 := 0x110e000040000101128000020a1120200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_37 ok_Table2_c29_38

private def t_Table2_c29_40 : NatCert :=
  .branch 62 t_Table2_c29_36 t_Table2_c29_39

private theorem ok_Table2_c29_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e441040401141169451024a5124300 9 t_Table2_c29_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114e441040400100008410024a5124300)
    (m2 := 0x114e040000000100008410020a1024300)
    (m3 := 0x10e040000000100008410020a1024300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_36 ok_Table2_c29_39

private def t_Table2_c29_41 : NatCert :=
  .branch 38 t_Table2_c29_35 t_Table2_c29_40

private theorem ok_Table2_c29_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e441040401141169451064a5124300 9 t_Table2_c29_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114e441040401141168000000a1024300)
    (m2 := 0x114e441040000100168000000a1024200)
    (m3 := 0x114e400000000100168000000a1024200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_35 ok_Table2_c29_40

private def t_Table2_c29_42 : NatCert :=
  .branch 32 t_Table2_c29_34 t_Table2_c29_41

private theorem ok_Table2_c29_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114e441040401141169451065a5124300 9 t_Table2_c29_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114e44104040114116940002021020300)
    (m2 := 0x114e44104040110012900002021020300)
    (m3 := 0x114e00000000110012900002021020300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_34 ok_Table2_c29_41

private def t_Table2_c29_43 : NatCert :=
  (.leaf [0x404c185e047c76027725022f112303500802153d027a3802])

private theorem ok_Table2_c29_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14c00000400110012100802801220100 8 t_Table2_c29_43 = true := by
  decide

private def t_Table2_c29_44 : NatCert :=
  (.leaf [0x304c5e0377012f1f2303252602767c023618080e04111502])

private theorem ok_Table2_c29_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10c00000400010000041806881224100 8 t_Table2_c29_44 = true := by
  decide

private def t_Table2_c29_45 : NatCert :=
  (.leaf [0x7c405e180477017a4c768004720e021f3d15032f112303])

private theorem ok_Table2_c29_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40000400010012000800881224000 8 t_Table2_c29_45 = true := by
  decide

private def t_Table2_c29_46 : NatCert :=
  (.leaf [0x4a01224c405e04772502232f1103767c021f153d03505a3203])

private theorem ok_Table2_c29_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10c00000440114012004802c80220000 8 t_Table2_c29_46 = true := by
  decide

private def t_Table2_c29_47 : NatCert :=
  (.leaf [
    0x08140e180472684462047a80767c047725022f2311031f153d03,
    0x4a504c40042c32223804365a305e04])

private theorem ok_Table2_c29_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40104440114112145902c81324100 9 t_Table2_c29_47 = true := by
  decide

private def t_Table2_c29_48 : NatCert :=
  .branch 26 t_Table2_c29_46 t_Table2_c29_47

private theorem ok_Table2_c29_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40104440114112145902c85324100 9 t_Table2_c29_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c40104440114112145802c80220000)
    (m2 := 0x114c40104440114012004802c80220000)
    (m3 := 0x114c00000440114012004802c80220000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_46 ok_Table2_c29_47

private def t_Table2_c29_49 : NatCert :=
  .branch 38 t_Table2_c29_45 t_Table2_c29_48

private theorem ok_Table2_c29_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40104440114112145906c85324100 9 t_Table2_c29_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c40104440114112000800881224100)
    (m2 := 0x114c40104400010012000800881224000)
    (m3 := 0x114c40000400010012000800881224000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_45 ok_Table2_c29_48

private def t_Table2_c29_50 : NatCert :=
  .branch 62 t_Table2_c29_44 t_Table2_c29_49

private theorem ok_Table2_c29_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40104440114116145906c85324100 9 t_Table2_c29_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c40104440010000041806c85324100)
    (m2 := 0x114c00000400010000041806881224100)
    (m3 := 0x10c00000400010000041806881224100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_44 ok_Table2_c29_49

private def t_Table2_c29_51 : NatCert :=
  .branch 32 t_Table2_c29_43 t_Table2_c29_50

private theorem ok_Table2_c29_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c40104440114116145906d85324100 9 t_Table2_c29_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c40104440114116140802801220100)
    (m2 := 0x114c40104440110012100802801220100)
    (m3 := 0x114c00000400110012100802801220100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_43 ok_Table2_c29_50

private def t_Table2_c29_52 : NatCert :=
  (.leaf [0x4c7602405e7c0375632f0309256d03473d025008027a3802])

private theorem ok_Table2_c29_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14602008400110812100802000000300 8 t_Table2_c29_52 = true := by
  decide

private def t_Table2_c29_53 : NatCert :=
  (.leaf [0x2f016d091f0325260236305e4c04767c02086e0e0375634703])

private theorem ok_Table2_c29_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10606008400010800041806080004300 8 t_Table2_c29_53 = true := by
  decide

private def t_Table2_c29_54 : NatCert :=
  (.leaf [0x767c80037a4c405e0409011f473d03752f02636d02720e02])

private theorem ok_Table2_c29_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114642008400010812000800080004200 8 t_Table2_c29_54 = true := by
  decide

private def t_Table2_c29_55 : NatCert :=
  (.leaf [0x6e5044037563026d0902252f02684a2203628014037a76021f473d03])

private theorem ok_Table2_c29_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10460610c000104902000802480100200 8 t_Table2_c29_55 = true := by
  decide

private def t_Table2_c29_56 : NatCert :=
  (.leaf [
    0x3230145a04404c5e22047a80767c04752f6303096d25031f473d03,
    0x2c08504a046e44686204721a380e04])

private theorem ok_Table2_c29_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11464610c440114912105902484104300 9 t_Table2_c29_56 = true := by
  decide

private def t_Table2_c29_57 : NatCert :=
  .branch 54 t_Table2_c29_55 t_Table2_c29_56

private theorem ok_Table2_c29_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11464610c440114912145902484104300 9 t_Table2_c29_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11464610c440114902000802484104300)
    (m2 := 0x11464610c000104902000802480100200)
    (m3 := 0x10460610c000104902000802480100200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_55 ok_Table2_c29_56

private def t_Table2_c29_58 : NatCert :=
  .branch 38 t_Table2_c29_54 t_Table2_c29_57

private theorem ok_Table2_c29_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11464610c440114912145906484104300 9 t_Table2_c29_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11464610c440114912000800080004300)
    (m2 := 0x11464610c400010812000800080004200)
    (m3 := 0x114642008400010812000800080004200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_54 ok_Table2_c29_57

private def t_Table2_c29_59 : NatCert :=
  .branch 62 t_Table2_c29_53 t_Table2_c29_58

private theorem ok_Table2_c29_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11464610c440114916145906484104300 9 t_Table2_c29_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11464610c440010800041806484104300)
    (m2 := 0x114606008400010800041806080004300)
    (m3 := 0x10606008400010800041806080004300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_53 ok_Table2_c29_58

private def t_Table2_c29_60 : NatCert :=
  .branch 32 t_Table2_c29_52 t_Table2_c29_59

private theorem ok_Table2_c29_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11464610c440114916145906584104300 9 t_Table2_c29_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11464610c440114916140802000000300)
    (m2 := 0x11464610c440110812100802000000300)
    (m3 := 0x114602008400110812100802000000300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_52 ok_Table2_c29_59

private def t_Table2_c29_61 : NatCert :=
  (.leaf [0x7a01504402684a22033e628014046e6d022529021f3d02])

private theorem ok_Table2_c29_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104006104000104106000022480100000 8 t_Table2_c29_61 = true := by
  decide

private def t_Table2_c29_62 : NatCert :=
  (.leaf [0x6e6844036214023e504a220469096d033d41021511027a807603])

private theorem ok_Table2_c29_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104406304000104126000000400320200 8 t_Table2_c29_62 = true := by
  decide

private def t_Table2_c29_63 : NatCert :=
  (.leaf [
    0x0523691104473b3d41041f256d090468224a033e507a1404777602,
    0x2f1d630b04157b81330480626e4404])

private theorem ok_Table2_c29_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30cc0630c000104926808802ca0320a20 9 t_Table2_c29_63 = true := by
  decide

private def t_Table2_c29_64 : NatCert :=
  .branch 41 t_Table2_c29_62 t_Table2_c29_63

private theorem ok_Table2_c29_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30cc0630c000104926808822ca0320a20 9 t_Table2_c29_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30cc0630c000104926000000400320a20)
    (m2 := 0x30cc0630c000104126000000400320200)
    (m3 := 0x104406304000104126000000400320200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_62 ok_Table2_c29_63

private def t_Table2_c29_65 : NatCert :=
  .branch 117 t_Table2_c29_61 t_Table2_c29_64

private theorem ok_Table2_c29_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30ce0630c000104926808822ca0320a20 9 t_Table2_c29_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x104006104000104926808822ca0320a20)
    (m2 := 0x104006104000104106808822ca0320a20)
    (m3 := 0x104006104000104106000022480320a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_61 ok_Table2_c29_64

private def t_Table2_c29_66 : NatCert :=
  (.leaf [0x4c01405e7c0329350218140280624403256d021f3d02])

private theorem ok_Table2_c29_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110002004400010112020022081100000 8 t_Table2_c29_66 = true := by
  decide

private def t_Table2_c29_67 : NatCert :=
  (.leaf [0x4c405e031814027b017c7602806244033d470215096d03])

private theorem ok_Table2_c29_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x118402004400010912000000001300200 8 t_Table2_c29_67 = true := by
  decide

private def t_Table2_c29_68 : NatCert :=
  (.leaf [0x41470215630223331d034c01405e7c030569090318140262804403])

private theorem ok_Table2_c29_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11000020c400010930008000821300220 8 t_Table2_c29_68 = true := by
  decide

private def t_Table2_c29_69 : NatCert :=
  (.leaf [
    0x11236905043b47413d041f09256d04184c405e047c760215140280624403,
    0x330b357b042981631d04])

private theorem ok_Table2_c29_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31840220c4000109328280228a1320a20 9 t_Table2_c29_69 = true := by
  decide

private def t_Table2_c29_70 : NatCert :=
  .branch 119 t_Table2_c29_68 t_Table2_c29_69

private theorem ok_Table2_c29_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c0220c4000109328280228a1320a20 9 t_Table2_c29_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11000020c4000109328280228a1320a20)
    (m2 := 0x11000020c4000109328280228a1320a20)
    (m3 := 0x11000020c400010930008000821320a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_68 ok_Table2_c29_69

private def t_Table2_c29_71 : NatCert :=
  .branch 47 t_Table2_c29_67 t_Table2_c29_70

private theorem ok_Table2_c29_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c0220c4000109328288228a1320a20 9 t_Table2_c29_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c0220c400010912000000001320a20)
    (m2 := 0x318c02204400010912000000001300200)
    (m3 := 0x118402004400010912000000001300200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_67 ok_Table2_c29_70

private def t_Table2_c29_72 : NatCert :=
  .branch 117 t_Table2_c29_66 t_Table2_c29_71

private theorem ok_Table2_c29_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318e0220c4000109328288228a1320a20 9 t_Table2_c29_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1100020044000109328288228a1320a20)
    (m2 := 0x1100020044000101128288228a1320a20)
    (m3 := 0x110002004400010112020022081320a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_66 ok_Table2_c29_71

private def t_Table2_c29_73 : NatCert :=
  (.leaf [0x4420628004141a380e040832265a04404c5e1804727c76036d150903, 0x7a6e68033e504a2204])

private theorem ok_Table2_c29_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114446104440114114104004505304300 8 t_Table2_c29_73 = true := by
  decide

private def t_Table2_c29_74 : NatCert :=
  (.leaf [
    0x1a38720e040832265a0422405e1804804c76036e6d027a7c7b0315093d03,
    0x4420684a043e14506204])

private theorem ok_Table2_c29_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c446104440114116104004505304300 9 t_Table2_c29_74 = true := by
  decide

private def t_Table2_c29_75 : NatCert :=
  .branch 71 t_Table2_c29_73 t_Table2_c29_74

private theorem ok_Table2_c29_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11c446104440114916104004505304300 9 t_Table2_c29_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11c446104440114114104004505304300)
    (m2 := 0x114446104440114114104004505304300)
    (m3 := 0x114446104440114114104004505304300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_73 ok_Table2_c29_74

private def t_Table2_c29_76 : NatCert :=
  (.leaf [0x20446280044a38720e04141a302604405e187c043e3d02352902, 0x4c7a6822043250085a04])

private theorem ok_Table2_c29_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114040104440114116125024505104100 8 t_Table2_c29_76 = true := by
  decide

private def t_Table2_c29_77 : NatCert :=
  (.leaf [
    0x141a6280043250085a044a38720e04304c02405e187c04253529031f3d02,
    0x2026446e043e7a682204])

private theorem ok_Table2_c29_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114044104440114116125026585104100 9 t_Table2_c29_77 = true := by
  decide

private def t_Table2_c29_78 : NatCert :=
  .branch 109 t_Table2_c29_76 t_Table2_c29_77

private theorem ok_Table2_c29_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114046104440114116125026585104100 9 t_Table2_c29_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114040104440114116125026585104100)
    (m2 := 0x114040104440114116125026585104100)
    (m3 := 0x114040104440114116125024505104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_76 ok_Table2_c29_77

private def t_Table2_c29_79 : NatCert :=
  (.leaf [0x4101404c185e047c76026911027725023b6347035008027a3802])

private theorem ok_Table2_c29_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14c00208400110830900002001020100 8 t_Table2_c29_79 = true := by
  decide

private def t_Table2_c29_80 : NatCert :=
  (.leaf [0x1123690504473b413d041525096d04404c5e18047c76025008027a3802, 0x7b350b77042963811d04])

private theorem ok_Table2_c29_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21cc02208400110832920022821220b20 9 t_Table2_c29_80 = true := by
  decide

private def t_Table2_c29_81 : NatCert :=
  .branch 51 t_Table2_c29_79 t_Table2_c29_80

private theorem ok_Table2_c29_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21cc02208400110832928022821220b20 9 t_Table2_c29_81 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21cc02208400110830900002021220b20)
    (m2 := 0x21cc02208400110830900002001020100)
    (m3 := 0x14c00208400110830900002001020100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_79 ok_Table2_c29_80

private def t_Table2_c29_82 : NatCert :=
  (.leaf [
    0x290b33050477256d031f093d03404c225e04684a6e4404727c7603,
    0x35473b03237b416904111d638104])

private theorem ok_Table2_c29_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218c46308400014932828022ca0020a20 9 t_Table2_c29_82 = true := by
  decide

private def t_Table2_c29_83 : NatCert :=
  (.leaf [0x3501256d0281631d037b7c0276305a03721a080e04773b1f3d04, 0x446e806204])

private theorem ok_Table2_c29_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4600c0400001028210020a4004100 8 t_Table2_c29_83 = true := by
  decide

private def t_Table2_c29_84 : NatCert :=
  (.leaf [
    0x1533093d04353b4169041a446203807c0276305a0372086e0e04,
    0x7b290b470463811d1104771f256d04])

private theorem ok_Table2_c29_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4620c0400009228290220a4224b00 9 t_Table2_c29_84 = true := by
  decide

private def t_Table2_c29_85 : NatCert :=
  .branch 5 t_Table2_c29_83 t_Table2_c29_84

private theorem ok_Table2_c29_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4620c0400009228290220a4224b20 9 t_Table2_c29_85 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4620c0400009228290220a4004100)
    (m2 := 0x318c4620c0400009228210020a4004100)
    (m3 := 0x318c4620c0400001028210020a4004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_83 ok_Table2_c29_84

private def t_Table2_c29_86 : NatCert :=
  (.leaf [0x25014a012630026901771102096d15330444726203085a1803])

private theorem ok_Table2_c29_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x842204040004100009006001220300 8 t_Table2_c29_86 = true := by
  decide

private def t_Table2_c29_87 : NatCert :=
  (.leaf [0x33291d81043b1f773d0409696d0326444a03723002636202085a1803, 0x254123350411150b0504])

private theorem ok_Table2_c29_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20084220c0400041228290268a1220b20 9 t_Table2_c29_87 = true := by
  decide

private def t_Table2_c29_88 : NatCert :=
  .branch 71 t_Table2_c29_86 t_Table2_c29_87

private theorem ok_Table2_c29_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20084220c0400049228290268a1220b20 9 t_Table2_c29_88 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20084220c0400041000090268a1220b20)
    (m2 := 0x200842204040004100009006001220b20)
    (m3 := 0x842204040004100009006001220300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_86 ok_Table2_c29_87

private def t_Table2_c29_89 : NatCert :=
  (.leaf [0x29631d81041123056904473b413d041533096d047c5e024c763003180e02, 0x251f02357b0b7704])

private theorem ok_Table2_c29_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218c022084000108228290228a1224a20 9 t_Table2_c29_89 = true := by
  decide

private def t_Table2_c29_90 : NatCert :=
  (.leaf [0x624c6803326e0e50043e1a803804413d0269096d035e407c180472307603, 0x084a5a2604151102])

private theorem ok_Table2_c29_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110446304440114036105004005224300 9 t_Table2_c29_90 = true := by
  decide

private def t_Table2_c29_91 : NatCert :=
  (.leaf [0x691163034a503e5a043b1f77250476304c03721a380e04405e187c04, 0x0826680347410262806e03])

private theorem ok_Table2_c29_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110c4430c440114834901006085024100 9 t_Table2_c29_91 = true := by
  decide

private def t_Table2_c29_92 : NatCert :=
  (.leaf [0x35771f2504111d638104150b0509045a0176304c03187c023e1a3803, 0x7b23694104473b3d03])

private theorem ok_Table2_c29_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218c002080400108269210028a5220a20 9 t_Table2_c29_92 = true := by
  decide

private def t_Table2_c29_93 : NatCert :=
  (.leaf [0x26506203381a0e034c40185e0480767c03096902256d7703151102, 0x3e4a68720408325a3004])

private theorem ok_Table2_c29_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110c42304440114014105006005224300 9 t_Table2_c29_93 = true := by
  decide

private def t_Table2_c29_94 : NatCert :=
  (.leaf [0x32265a30044a380e034c40185e04807c76030b7b0205230209156d03, 0x08721a68043e625003])

private theorem ok_Table2_c29_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x118442104440114014105004805204b20 9 t_Table2_c29_94 = true := by
  decide

private def t_Table2_c29_95 : NatCert :=
  (.leaf [0x328038037c180277256d0311631d8104234105035a30760315091f3d04, 0x0b7b35030e5002])

private theorem ok_Table2_c29_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c020080401000221250028a1224a20 9 t_Table2_c29_95 = true := by
  decide

private def t_Table2_c29_96 : NatCert :=
  (.leaf [0x77256d036923410504151f093d043e803862040e4a50037c1802, 0x357b0b031163811d04])

private theorem ok_Table2_c29_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31880220c0001040261200028a1224a20 9 t_Table2_c29_96 = true := by
  decide

private def t_Table2_c29_97 : NatCert :=
  (.leaf [
    0x4c18405e0477256d0311631d810441236905047c807603151f093d04,
    0x3e50325a040b7b3503381a622604084a720e04])

private theorem ok_Table2_c29_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4220c4401140361240068a5224b20 10 t_Table2_c29_97 = true := by
  decide

private def t_Table2_c29_98 : NatCert :=
  .branch 48 t_Table2_c29_96 t_Table2_c29_97

private theorem ok_Table2_c29_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4220c4401140361250068a5224b20 10 t_Table2_c29_98 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4220c4401140261200028a5224b20)
    (m2 := 0x318c4220c0001040261200028a1224a20)
    (m3 := 0x31880220c0001040261200028a1224a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_96 ok_Table2_c29_97

private def t_Table2_c29_99 : NatCert :=
  .branch 104 t_Table2_c29_95 t_Table2_c29_98

private theorem ok_Table2_c29_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4230c4401140361250068a5224b20 10 t_Table2_c29_99 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c020080401140361250068a5224b20)
    (m2 := 0x318c020080401000221250068a5224b20)
    (m3 := 0x318c020080401000221250028a1224b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_95 ok_Table2_c29_98

private def t_Table2_c29_100 : NatCert :=
  .branch 59 t_Table2_c29_94 t_Table2_c29_99

private theorem ok_Table2_c29_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4230c4401140369250068a5224b20 10 t_Table2_c29_100 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4230c4401140141050068a5224b20)
    (m2 := 0x318c42104440114014105004805204b20)
    (m3 := 0x118442104440114014105004805204b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_94 ok_Table2_c29_99

private def t_Table2_c29_101 : NatCert :=
  .branch 71 t_Table2_c29_93 t_Table2_c29_100

private theorem ok_Table2_c29_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4230c4401148369250068a5224b20 10 t_Table2_c29_101 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4230c4401140141050068a5224b20)
    (m2 := 0x310c42304440114014105006005224b20)
    (m3 := 0x110c42304440114014105006005224300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_93 ok_Table2_c29_100

private def t_Table2_c29_102 : NatCert :=
  .branch 110 t_Table2_c29_92 t_Table2_c29_101

private theorem ok_Table2_c29_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4630c4401148369250068a5224b20 10 t_Table2_c29_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218c002080401148369250068a5224b20)
    (m2 := 0x218c002080400108269250068a5224b20)
    (m3 := 0x218c002080400108269210028a5224b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_92 ok_Table2_c29_101

private def t_Table2_c29_103 : NatCert :=
  .branch 51 t_Table2_c29_91 t_Table2_c29_102

private theorem ok_Table2_c29_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4630c44011483692d0068a5224b20 10 t_Table2_c29_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4630c4401148349010060a5224b20)
    (m2 := 0x318c4630c440114834901006085024100)
    (m3 := 0x110c4430c440114834901006085024100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_91 ok_Table2_c29_102

private def t_Table2_c29_104 : NatCert :=
  .branch 41 t_Table2_c29_90 t_Table2_c29_103

private theorem ok_Table2_c29_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4630c44011483692d0268a5224b20 10 t_Table2_c29_104 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4630c440114836105004005224b20)
    (m2 := 0x318c4630c440114036105004005224300)
    (m3 := 0x110446304440114036105004005224300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_90 ok_Table2_c29_103

private def t_Table2_c29_105 : NatCert :=
  .branch 68 t_Table2_c29_89 t_Table2_c29_104

private theorem ok_Table2_c29_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318c4630c44011493692d0268a5224b20 10 t_Table2_c29_105 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318c4630c4400108228290268a5224b20)
    (m2 := 0x318c022084000108228290228a1224b20)
    (m3 := 0x218c022084000108228290228a1224a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_89 ok_Table2_c29_104

private def t_Table2_c29_106 : NatCert :=
  .branch 122 t_Table2_c29_88 t_Table2_c29_105

private theorem ok_Table2_c29_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31cc4630c44011493692d0268a5224b20 10 t_Table2_c29_106 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20084220c44011493692d0268a5224b20)
    (m2 := 0x20084220c04000493692d0268a5224b20)
    (m3 := 0x20084220c0400049228290268a5224b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_88 ok_Table2_c29_105

private def t_Table2_c29_107 : NatCert :=
  .branch 34 t_Table2_c29_85 t_Table2_c29_106

private theorem ok_Table2_c29_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31cc4630c44011493692d026ca5224b20 10 t_Table2_c29_107 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31cc4630c4401149369290220a4224b20)
    (m2 := 0x31cc4630c4400009228290220a4224b20)
    (m3 := 0x318c4620c0400009228290220a4224b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_85 ok_Table2_c29_106

private def t_Table2_c29_108 : NatCert :=
  .branch 20 t_Table2_c29_82 t_Table2_c29_107

private theorem ok_Table2_c29_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31cc4630c44011493692d026ca5324b20 10 t_Table2_c29_108 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31cc4630c44011493692d022ca0020a20)
    (m2 := 0x31cc4630c440114932828022ca0020a20)
    (m3 := 0x31cc46308400014932828022ca0020a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_82 ok_Table2_c29_107

private def t_Table2_c29_109 : NatCert :=
  .branch 32 t_Table2_c29_81 t_Table2_c29_108

private theorem ok_Table2_c29_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31cc4630c44011493692d026da5324b20 10 t_Table2_c29_109 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31cc4630c440114936928022821220b20)
    (m2 := 0x31cc4630c440110832928022821220b20)
    (m3 := 0x31cc02208400110832928022821220b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_81 ok_Table2_c29_108

private def t_Table2_c29_110 : NatCert :=
  .branch 117 t_Table2_c29_78 t_Table2_c29_109

private theorem ok_Table2_c29_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4630c44011493692d026da5324b20 10 t_Table2_c29_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11404610444011493692d026da5324b20)
    (m2 := 0x11404610444011411692d026da5324b20)
    (m3 := 0x114046104440114116125026585324b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_78 ok_Table2_c29_109

private def t_Table2_c29_111 : NatCert :=
  .branch 47 t_Table2_c29_75 t_Table2_c29_110

private theorem ok_Table2_c29_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4630c44011493692d826da5324b20 10 t_Table2_c29_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4630c440114916104004505324b20)
    (m2 := 0x31ce46304440114916104004505304300)
    (m3 := 0x11c446104440114916104004505304300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_75 ok_Table2_c29_110

private def t_Table2_c29_112 : NatCert :=
  .branch 44 t_Table2_c29_72 t_Table2_c29_111

private theorem ok_Table2_c29_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4630c44011493692d926da5324b20 10 t_Table2_c29_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4630c4401149328288228a1324b20)
    (m2 := 0x31ce4630c4000109328288228a1320a20)
    (m3 := 0x318e0220c4000109328288228a1320a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_72 ok_Table2_c29_111

private def t_Table2_c29_113 : NatCert :=
  .branch 54 t_Table2_c29_65 t_Table2_c29_112

private theorem ok_Table2_c29_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4630c44011493696d926da5324b20 10 t_Table2_c29_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4630c440114926808822da5324b20)
    (m2 := 0x31ce4630c000104926808822ca0320a20)
    (m3 := 0x30ce0630c000104926808822ca0320a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_65 ok_Table2_c29_112

private def t_Table2_c29_114 : NatCert :=
  .branch 23 t_Table2_c29_60 t_Table2_c29_113

private theorem ok_Table2_c29_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4630c44011493696d926da5b24b20 10 t_Table2_c29_114 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4630c44011493696d906584104300)
    (m2 := 0x31ce4630c440114916145906584104300)
    (m3 := 0x31ce4610c440114916145906584104300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_60 ok_Table2_c29_113

private def t_Table2_c29_115 : NatCert :=
  .branch 111 t_Table2_c29_51 t_Table2_c29_114

private theorem ok_Table2_c29_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4e30c44011493696d926da5b24b20 10 t_Table2_c29_115 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c4010444011493696d926da5b24b20)
    (m2 := 0x114c4010444011411616d926da5b24b20)
    (m3 := 0x114c40104440114116145906d85324b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_51 ok_Table2_c29_114

private def t_Table2_c29_116 : NatCert :=
  .branch 93 t_Table2_c29_42 t_Table2_c29_115

private theorem ok_Table2_c29_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4e30c64011493696d926da5b24b20 10 t_Table2_c29_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4410404011493696d926da5b24b20)
    (m2 := 0x114e44104040114116945106da5b24b20)
    (m3 := 0x114e441040401141169451065a5124300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_42 ok_Table2_c29_115

private def t_Table2_c29_117 : NatCert :=
  .branch 77 t_Table2_c29_33 t_Table2_c29_116

private theorem ok_Table2_c29_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31ce4e30c64013493696d926da5b24b20 10 t_Table2_c29_117 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31ce4e30c44010411416d926da5b24b20)
    (m2 := 0x11444e10444010411416d104525b24b20)
    (m3 := 0x11444e10444010411416d104525b04300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_33 ok_Table2_c29_116

private def t_Table2_c29_118 : NatCert :=
  .branch 120 t_Table2_c29_26 t_Table2_c29_117

private theorem ok_Table2_c29_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31de4e30c64013493696d926da5b24b20 10 t_Table2_c29_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30820a20c64013493696d926da5b24b20)
    (m2 := 0x30820a20860003083696d926da5b24b20)
    (m3 := 0x30820a208600030832928922ca5b24b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_26 ok_Table2_c29_117

private def t_Table2_c29_119 : NatCert :=
  .branch 116 t_Table2_c29_21 t_Table2_c29_118

private theorem ok_Table2_c29_119 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31df4e30c64013493696d926da5b24b20 10 t_Table2_c29_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21880a20864013493696d926da5b24b20)
    (m2 := 0x21880a20824002092696d926da5b24b20)
    (m3 := 0x21880a2082400209268698229a5b24b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_21 ok_Table2_c29_118

private def t_Table2_c29_120 : NatCert :=
  .branch 92 t_Table2_c29_14 t_Table2_c29_119

private theorem ok_Table2_c29_120 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31df4e30c74013493696d926da5b24b20 10 t_Table2_c29_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31df4a20800002093696d926da5b24b20)
    (m2 := 0x218f0a208000020922869926da5b24b20)
    (m3 := 0x218f0a2080000209228699268a1a20b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c29_14 ok_Table2_c29_119

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_29`. -/
theorem Table2_132_chunk_29 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31df4e30c74013493696d926da5b24b20 10 c = true :=
  ⟨t_Table2_c29_120, ok_Table2_c29_120⟩

private def t_Table2_c30_0 : NatCert :=
  (.leaf [0x1801305e40032068027c7602785a0850041d6502212d0f03173502])

private theorem ok_Table2_c30_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11400120440100010021200321808100 8 t_Table2_c30_0 = true := by
  decide

private def t_Table2_c30_1 : NatCert :=
  (.leaf [0x5a7630031d1b02682002086e50036561025e407c18041735022d0302])

private theorem ok_Table2_c30_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10404122440100010021200129800108 8 t_Table2_c30_1 = true := by
  decide

private def t_Table2_c30_2 : NatCert :=
  (.leaf [0x7c1802085002405e6e6804785a3076046501617f020d09027d833503])

private theorem ok_Table2_c30_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1404122440100010021000001002300 8 t_Table2_c30_2 = true := by
  decide

private def t_Table2_c30_3 : NatCert :=
  (.leaf [0x450115010d6502837d3503407c5e18046820026e085003785a307604])

private theorem ok_Table2_c30_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x831404120440100210021000101202100 8 t_Table2_c30_3 = true := by
  decide

private def t_Table2_c30_4 : NatCert :=
  (.leaf [0x185e025a300803682002406e5003275b1503787c76031d650217333503])

private theorem ok_Table2_c30_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114041204c0100010029008121a00100 8 t_Table2_c30_4 = true := by
  decide

private def t_Table2_c30_5 : NatCert :=
  (.leaf [0x407c185e047d3502176f1d036820026e0850032b1b0f0378307603])

private theorem ok_Table2_c30_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3140c100400100010021080129808100 8 t_Table2_c30_5 = true := by
  decide

private def t_Table2_c30_6 : NatCert :=
  (.leaf [0x0d2b0f03610927035e7c18032068027d7f83035a30760378086e5004, 0x6f651d03])

private theorem ok_Table2_c30_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b140c12244010000000108812100a300 8 t_Table2_c30_6 = true := by
  decide

private def t_Table2_c30_7 : NatCert :=
  (.leaf [
    0x271b617f0417831d6504407c5e18046820026e085003785a307604,
    0x45096f33040f671503042b0d7d3504])

private theorem ok_Table2_c30_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b140c1a2440100210029088129a0a308 9 t_Table2_c30_7 = true := by
  decide

private def t_Table2_c30_8 : NatCert :=
  .branch 63 t_Table2_c30_6 t_Table2_c30_7

private theorem ok_Table2_c30_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b140c1a2440100218029088129a0a308 9 t_Table2_c30_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b140c1a2440100000001088129a0a308)
    (m2 := 0x8b140c12244010000000108812100a308)
    (m3 := 0x8b140c12244010000000108812100a300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_6 ok_Table2_c30_7

private def t_Table2_c30_9 : NatCert :=
  .branch 91 t_Table2_c30_5 t_Table2_c30_8

private theorem ok_Table2_c30_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b140c1a24c0100218029088129a0a308 9 t_Table2_c30_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b140c100400100218029088129a0a308)
    (m2 := 0x3140c100400100010021080129a0a308)
    (m3 := 0x3140c100400100010021080129808100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_5 ok_Table2_c30_8

private def t_Table2_c30_10 : NatCert :=
  .branch 115 t_Table2_c30_4 t_Table2_c30_9

private theorem ok_Table2_c30_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b148c1a24c0100218029088129a0a308 9 t_Table2_c30_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114041204c0100218029088129a0a308)
    (m2 := 0x114041204c0100010029088129a0a308)
    (m3 := 0x114041204c0100010029008121a0a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_4 ok_Table2_c30_9

private def t_Table2_c30_11 : NatCert :=
  .branch 45 t_Table2_c30_3 t_Table2_c30_10

private theorem ok_Table2_c30_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b148c1a24c0100218029288129a0a308 9 t_Table2_c30_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b148c1a24c0100210021000101a0a308)
    (m2 := 0x8b148c1a0440100210021000101202100)
    (m3 := 0x831404120440100210021000101202100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_3 ok_Table2_c30_10

private def t_Table2_c30_12 : NatCert :=
  .branch 33 t_Table2_c30_2 t_Table2_c30_11

private theorem ok_Table2_c30_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b148c1a24c0100218029288329a0a308 9 t_Table2_c30_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b148c1a24c0100218021000001002308)
    (m2 := 0x8b148c1a24c0100010021000001002300)
    (m3 := 0x8b1404122440100010021000001002300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_2 ok_Table2_c30_11

private def t_Table2_c30_13 : NatCert :=
  .branch 121 t_Table2_c30_1 t_Table2_c30_12

private theorem ok_Table2_c30_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b348c1a24c0100218029288329a0a308 9 t_Table2_c30_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x104041224c0100218029288329a0a308)
    (m2 := 0x10404122440100018029288329a0a308)
    (m3 := 0x10404122440100010021200129a0a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_1 ok_Table2_c30_12

private def t_Table2_c30_14 : NatCert :=
  .branch 109 t_Table2_c30_0 t_Table2_c30_13

private theorem ok_Table2_c30_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b348e1a24c0100218029288329a0a308 9 t_Table2_c30_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x811400120440100218029288329a0a308)
    (m2 := 0x11400120440100010029288329a0a308)
    (m3 := 0x1140012044010001002120032180a308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c30_0 ok_Table2_c30_13

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_30`. -/
theorem Table2_132_chunk_30 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b348e1a24c0100218029288329a0a308 9 c = true :=
  ⟨t_Table2_c30_14, ok_Table2_c30_14⟩

end ForbiddenDifferences
