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
# Branch-and-Bound Certificates for Table2 (Part 16)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c37_0 : NatCert :=
  (.leaf [0x227a024c405e180450325a26040b5102808102394302492b02])

private theorem ok_Table2_c37_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x304000000440312090204084401000800 8 t_Table2_c37_0 = true := by
  decide

private def t_Table2_c37_1 : NatCert :=
  (.leaf [0x260150224c40045a185e037a143280043901432502615102818302])

private theorem ok_Table2_c37_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb04000002440310090204006401100000 8 t_Table2_c37_1 = true := by
  decide

private def t_Table2_c37_2 : NatCert :=
  (.leaf [0x197d1d83042b4f31070443613739040f0b51038180027a4c224004, 0x257749031f472903])

private theorem ok_Table2_c37_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb248000020002928902820a24a2008880 8 t_Table2_c37_2 = true := by
  decide

private def t_Table2_c37_3 : NatCert :=
  (.leaf [
    0x831d817d0419611f5b044729510b04225026034c18405e0432147a8004,
    0x25774903370f3943044f31072b04])

private theorem ok_Table2_c37_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb248000024803928902860a64a3108880 9 t_Table2_c37_3 = true := by
  decide

private def t_Table2_c37_4 : NatCert :=
  .branch 90 t_Table2_c37_2 t_Table2_c37_3

private theorem ok_Table2_c37_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb248000024c03928902860a64a3108880 9 t_Table2_c37_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb248000020002928902860a64a3108880)
    (m2 := 0xb248000020002928902820a24a3108880)
    (m3 := 0xb248000020002928902820a24a2008880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_2 ok_Table2_c37_3

private def t_Table2_c37_5 : NatCert :=
  .branch 13 t_Table2_c37_1 t_Table2_c37_4

private theorem ok_Table2_c37_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb248000024c03928902860a64a310a880 9 t_Table2_c37_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb248000024c03928902860a6401100000)
    (m2 := 0xb248000024c0392890204006401100000)
    (m3 := 0xb24800002440310090204006401100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_1 ok_Table2_c37_4

private def t_Table2_c37_6 : NatCert :=
  .branch 19 t_Table2_c37_0 t_Table2_c37_5

private theorem ok_Table2_c37_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb248000024c03928902860a64a318a880 9 t_Table2_c37_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb248000024c03928902860a4401000800)
    (m2 := 0xb248000024c0392090204084401000800)
    (m3 := 0xb24800000440312090204084401000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_0 ok_Table2_c37_5

private def t_Table2_c37_7 : NatCert :=
  (.leaf [0x5436022c7402303102767c0226084403774f49033981020b5102])

private theorem ok_Table2_c37_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210d00000001282100243104000000900 8 t_Table2_c37_7 = true := by
  decide

private def t_Table2_c37_8 : NatCert :=
  (.leaf [0x30012b01370f3903471d510336187c035444022c26087404])

private theorem ok_Table2_c37_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x101000000012009002c1184021008100 8 t_Table2_c37_8 = true := by
  decide

private def t_Table2_c37_9 : NatCert :=
  (.leaf [0x367c180354440226082c74043901432502307602615102818302])

private theorem ok_Table2_c37_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10500002001200180241106001000100 8 t_Table2_c37_9 = true := by
  decide

private def t_Table2_c37_10 : NatCert :=
  (.leaf [0x0826300354367c1804510b024443027476021d398103611302])

private theorem ok_Table2_c37_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210500002001200180241004021080900 8 t_Table2_c37_10 = true := by
  decide

private def t_Table2_c37_11 : NatCert :=
  (.leaf [0x2c300283710254367c1804813902471d0b5104767402084402])

private theorem ok_Table2_c37_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10520000001200900241100021000900 8 t_Table2_c37_11 = true := by
  decide

private def t_Table2_c37_12 : NatCert :=
  (.leaf [
    0x134f0731041d7d83810447290b5104302c020826440354367c1804747602,
    0x43711f610437390f4904])

private theorem ok_Table2_c37_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa305200020012829802c31240a1088980 9 t_Table2_c37_12 = true := by
  decide

private def t_Table2_c37_13 : NatCert :=
  .branch 37 t_Table2_c37_11 t_Table2_c37_12

private theorem ok_Table2_c37_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa305200020012829802c31260a1088980 9 t_Table2_c37_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa30520002001282980241100021008980)
    (m2 := 0xa30520002001200900241100021000900)
    (m3 := 0xa10520000001200900241100021000900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_11 ok_Table2_c37_12

private def t_Table2_c37_14 : NatCert :=
  .branch 43 t_Table2_c37_10 t_Table2_c37_13

private theorem ok_Table2_c37_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa305200020012829802c31a60a1088980 9 t_Table2_c37_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa30520002001282980241004021088980)
    (m2 := 0xa30520002001200180241004021080900)
    (m3 := 0x210500002001200180241004021080900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_10 ok_Table2_c37_13

private def t_Table2_c37_15 : NatCert :=
  .branch 13 t_Table2_c37_9 t_Table2_c37_14

private theorem ok_Table2_c37_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa305200020012829802c31a60a108a980 9 t_Table2_c37_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa305200020012829802c31a6001000100)
    (m2 := 0xa30520002001282980241106001000100)
    (m3 := 0xa30520002001200180241106001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_9 ok_Table2_c37_14

private def t_Table2_c37_16 : NatCert :=
  .branch 119 t_Table2_c37_8 t_Table2_c37_15

private theorem ok_Table2_c37_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa30d200020012829802c31a60a108a980 9 t_Table2_c37_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x101000020012829802c31a60a108a980)
    (m2 := 0x101000000012009002c31a60a108a980)
    (m3 := 0x101000000012009002c118402108a980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_8 ok_Table2_c37_15

private def t_Table2_c37_17 : NatCert :=
  .branch 25 t_Table2_c37_7 t_Table2_c37_16

private theorem ok_Table2_c37_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa30d200020012829802c31a60a308a980 9 t_Table2_c37_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa30d200020012829802c3104000000900)
    (m2 := 0xa30d20002001282100243104000000900)
    (m3 := 0xa30d00000001282100243104000000900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_7 ok_Table2_c37_16

private def t_Table2_c37_18 : NatCert :=
  (.leaf [0x205a443e04774f49033031020b510239810254367c03])

private theorem ok_Table2_c37_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210800000041282104243000100000800 8 t_Table2_c37_18 = true := by
  decide

private def t_Table2_c37_19 : NatCert :=
  (.leaf [0x187c02361a3003545a443e043937027d81024f51020b0702])

private theorem ok_Table2_c37_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2300000000412801042c1000005000880 8 t_Table2_c37_19 = true := by
  decide

private def t_Table2_c37_20 : NatCert :=
  (.leaf [
    0x492b2507041d7d8381044f615b51045a3002201a443e045436187c04,
    0x0d77311304710b472904430f393704])

private theorem ok_Table2_c37_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa308200020c12829842c30a212508a880 9 t_Table2_c37_20 = true := by
  decide

private def t_Table2_c37_21 : NatCert :=
  .branch 31 t_Table2_c37_19 t_Table2_c37_20

private theorem ok_Table2_c37_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa308200020c12829842c30a21a508a880 9 t_Table2_c37_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa308200020c12829842c1000005000880)
    (m2 := 0xa308200020c12801042c1000005000880)
    (m3 := 0xa300000000412801042c1000005000880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_19 ok_Table2_c37_20

private def t_Table2_c37_22 : NatCert :=
  .branch 25 t_Table2_c37_18 t_Table2_c37_21

private theorem ok_Table2_c37_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa308200020c12829842c30a21a708a880 9 t_Table2_c37_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa308200020c12829842c3000100000800)
    (m2 := 0xa308200020c1282104243000100000800)
    (m3 := 0xa30800000041282104243000100000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_18 ok_Table2_c37_21

private def t_Table2_c37_23 : NatCert :=
  (.leaf [0x8001562c1a03383902224c405e04432502615102818302])

private theorem ok_Table2_c37_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb00000002404210090300102404000000 8 t_Table2_c37_23 = true := by
  decide

private def t_Table2_c37_24 : NatCert :=
  (.leaf [0x1a302003365e1803383902807c760361432503818302])

private theorem ok_Table2_c37_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb10400002400000080341002105000000 8 t_Table2_c37_24 = true := by
  decide

private def t_Table2_c37_25 : NatCert :=
  (.leaf [0x56014c5e1803807c76037a403e03394302818302615102])

private theorem ok_Table2_c37_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14400002404210094200000001000000 8 t_Table2_c37_25 = true := by
  decide

private def t_Table2_c37_26 : NatCert :=
  (.leaf [0x80146203201a5403322c08033839025a7602432502818302615102])

private theorem ok_Table2_c37_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb00400006041200080304102104100100 8 t_Table2_c37_26 = true := by
  decide

private def t_Table2_c37_27 : NatCert :=
  (.leaf [0x367c180339015e6e02307602432502203e02818302615102])

private theorem ok_Table2_c37_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10404002400200084241002101000000 8 t_Table2_c37_27 = true := by
  decide

private def t_Table2_c37_28 : NatCert :=
  (.leaf [0x5e4c027a7c7603393802432502180802615102818302])

private theorem ok_Table2_c37_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa14400002400210080300002001000100 8 t_Table2_c37_28 = true := by
  decide

private def t_Table2_c37_29 : NatCert :=
  (.leaf [0x5a30025e184c03767c02086e02432502818302615102])

private theorem ok_Table2_c37_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10404002440210080001002001000100 8 t_Table2_c37_29 = true := by
  decide

private def t_Table2_c37_30 : NatCert :=
  (.leaf [0x1a01626e0239014c2202807a7c03432502615102818302])

private theorem ok_Table2_c37_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14004006000210080200002404000000 8 t_Table2_c37_30 = true := by
  decide

private def t_Table2_c37_31 : NatCert :=
  (.leaf [0x5e541803621a0239014c4a027c7602432502818302615102])

private theorem ok_Table2_c37_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10400006401214080200002005000000 8 t_Table2_c37_31 = true := by
  decide

private def t_Table2_c37_32 : NatCert :=
  (.leaf [0x1a623e14045e184c2204807a7c76043901432502818302615102, 0x2c30365404084a446e04])

private theorem ok_Table2_c37_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006401214184241102405100100 9 t_Table2_c37_32 = true := by
  decide

private def t_Table2_c37_33 : NatCert :=
  .branch 50 t_Table2_c37_31 t_Table2_c37_32

private theorem ok_Table2_c37_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006401214184245102405100100 9 t_Table2_c37_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006401214080200002005100100)
    (m2 := 0xb14404006401214080200002005000000)
    (m3 := 0xa10400006401214080200002005000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_31 ok_Table2_c37_32

private def t_Table2_c37_34 : NatCert :=
  .branch 90 t_Table2_c37_30 t_Table2_c37_33

private theorem ok_Table2_c37_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006441214184245102405100100 9 t_Table2_c37_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006000210184245102405100100)
    (m2 := 0xb14004006000210080200002405100100)
    (m3 := 0xb14004006000210080200002404000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_30 ok_Table2_c37_33

private def t_Table2_c37_35 : NatCert :=
  .branch 56 t_Table2_c37_29 t_Table2_c37_34

private theorem ok_Table2_c37_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006441214184345102405100100 9 t_Table2_c37_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006441210080001002405100100)
    (m2 := 0xb14404002440210080001002001000100)
    (m3 := 0xa10404002440210080001002001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_29 ok_Table2_c37_34

private def t_Table2_c37_36 : NatCert :=
  .branch 32 t_Table2_c37_28 t_Table2_c37_35

private theorem ok_Table2_c37_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006441214184345102505100100 9 t_Table2_c37_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006441214184340002001000100)
    (m2 := 0xb14404006440210080300002001000100)
    (m3 := 0xb14400002400210080300002001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_28 ok_Table2_c37_35

private def t_Table2_c37_37 : NatCert :=
  .branch 86 t_Table2_c37_27 t_Table2_c37_36

private theorem ok_Table2_c37_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006445214184345102505100100 9 t_Table2_c37_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404002400200084345102505100100)
    (m2 := 0xa10404002400200084241002105100100)
    (m3 := 0xa10404002400200084241002101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_27 ok_Table2_c37_36

private def t_Table2_c37_38 : NatCert :=
  .branch 64 t_Table2_c37_26 t_Table2_c37_37

private theorem ok_Table2_c37_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006445214194345102505100100 9 t_Table2_c37_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006445200080304102505100100)
    (m2 := 0xb14400006041200080304102104100100)
    (m3 := 0xb00400006041200080304102104100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_26 ok_Table2_c37_37

private def t_Table2_c37_39 : NatCert :=
  .branch 38 t_Table2_c37_25 t_Table2_c37_38

private theorem ok_Table2_c37_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006445214194345106505100100 9 t_Table2_c37_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404006445214194200000001000100)
    (m2 := 0xb14404006404210094200000001000000)
    (m3 := 0xb14400002404210094200000001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_25 ok_Table2_c37_38

private def t_Table2_c37_40 : NatCert :=
  .branch 80 t_Table2_c37_24 t_Table2_c37_39

private theorem ok_Table2_c37_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14404006445314194345106505100100 9 t_Table2_c37_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14404002400000080345106505100100)
    (m2 := 0xb10400002400000080341002105100100)
    (m3 := 0xb10400002400000080341002105000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_24 ok_Table2_c37_39

private def t_Table2_c37_41 : NatCert :=
  .branch 120 t_Table2_c37_23 t_Table2_c37_40

private theorem ok_Table2_c37_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb15404006445314194345106505100100 9 t_Table2_c37_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb00000006445314194345106505100100)
    (m2 := 0xb00000002404210094345106505100100)
    (m3 := 0xb00000002404210090300102405100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_23 ok_Table2_c37_40

private def t_Table2_c37_42 : NatCert :=
  (.leaf [0x7d013801801a20033739610f041f835b0381472903367c185e04307602])

private theorem ok_Table2_c37_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb304000024800008003c1020185008000 8 t_Table2_c37_42 = true := by
  decide

private def t_Table2_c37_43 : NatCert :=
  (.leaf [
    0x717d83810447291d0b04373938031a30200336185e03807c7603,
    0x1f1961430425490f2b047731135b04])

private theorem ok_Table2_c37_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb30c200024800028803c30a21a7088800 9 t_Table2_c37_43 = true := by
  decide

private def t_Table2_c37_44 : NatCert :=
  .branch 7 t_Table2_c37_42 t_Table2_c37_43

private theorem ok_Table2_c37_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb30c200024800028803c30a21a7088880 9 t_Table2_c37_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb30c200024800028803c30a21a5008000)
    (m2 := 0xb30c200024800028803c1020185008000)
    (m3 := 0xb30c200024800008003c1020185008000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_42 ok_Table2_c37_43

private def t_Table2_c37_45 : NatCert :=
  (.leaf [0x362c0e03192b02184c22035e7a7c033014020f373903471d5103])

private theorem ok_Table2_c37_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x140000004002108002c118042310c000 8 t_Table2_c37_45 = true := by
  decide

private def t_Table2_c37_46 : NatCert :=
  (.leaf [0x2c22027a5e7c034c30760336180e0371492b033981020b5102])

private theorem ok_Table2_c37_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x214420000400212000241180401004800 8 t_Table2_c37_46 = true := by
  decide

private def t_Table2_c37_47 : NatCert :=
  (.leaf [0x364c5e032c2202767c027a0e1403510b023031024f4902398102])

private theorem ok_Table2_c37_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x214400000400292000243100400104800 8 t_Table2_c37_47 = true := by
  decide

private def t_Table2_c37_48 : NatCert :=
  (.leaf [0x2b2537490436304c5e041f5b61032c22027a7c7603180e14037d838103, 0x314f02])

private theorem ok_Table2_c37_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344000024800920000c3182481104000 8 t_Table2_c37_48 = true := by
  decide

private def t_Table2_c37_49 : NatCert :=
  (.leaf [
    0x2b253107044f615b5104291d471f042c22027a7c7603180e1403,
    0x7181837d044937390f04365e4c3004])

private theorem ok_Table2_c37_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200024802928002c31a24a110c080 9 t_Table2_c37_49 = true := by
  decide

private def t_Table2_c37_50 : NatCert :=
  .branch 11 t_Table2_c37_48 t_Table2_c37_49

private theorem ok_Table2_c37_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200024802928002c31a24a110c880 9 t_Table2_c37_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344200024802928002c31a2481104000)
    (m2 := 0xa344200024802928000c3182481104000)
    (m3 := 0xa344200024800920000c3182481104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_48 ok_Table2_c37_49

private def t_Table2_c37_51 : NatCert :=
  .branch 25 t_Table2_c37_47 t_Table2_c37_50

private theorem ok_Table2_c37_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200024802928002c31a24a310c880 9 t_Table2_c37_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344200024802928002c3100400104800)
    (m2 := 0xa34420002480292000243100400104800)
    (m3 := 0xa34400000400292000243100400104800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_47 ok_Table2_c37_50

private def t_Table2_c37_52 : NatCert :=
  .branch 19 t_Table2_c37_46 t_Table2_c37_51

private theorem ok_Table2_c37_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200024802928002c31a24a318c880 9 t_Table2_c37_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344200024802928002c31a0401004800)
    (m2 := 0xa34420002480292000241180401004800)
    (m3 := 0xa34420000400212000241180401004800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_46 ok_Table2_c37_51

private def t_Table2_c37_53 : NatCert :=
  .branch 119 t_Table2_c37_45 t_Table2_c37_52

private theorem ok_Table2_c37_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa34c200024802928002c31a24a318c880 9 t_Table2_c37_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x140000024802928002c31a24a318c880)
    (m2 := 0x140000004002108002c31a24a318c880)
    (m3 := 0x140000004002108002c118042318c880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_45 ok_Table2_c37_52

private def t_Table2_c37_54 : NatCert :=
  (.leaf [0x404c22035e3654032c6e02510b021d2981037c76021961023101])

private theorem ok_Table2_c37_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210404002401210010042120422000800 8 t_Table2_c37_54 = true := by
  decide

private def t_Table2_c37_55 : NatCert :=
  (.leaf [0x54011a6202185e4c400419136103510b027c7602291d8103])

private theorem ok_Table2_c37_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x210400006401210010000020027080800 8 t_Table2_c37_55 = true := by
  decide

private def t_Table2_c37_56 : NatCert :=
  (.leaf [0x3e01196102626e02562202510b021d298103807a7603133102])

private theorem ok_Table2_c37_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x304404006004200004002020422080800 8 t_Table2_c37_56 = true := by
  decide

private def t_Table2_c37_57 : NatCert :=
  (.leaf [0x7c016e015e404c220476785a030b015161021d298103133102])

private theorem ok_Table2_c37_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x211404002440210010002020420080800 8 t_Table2_c37_57 = true := by
  decide

private def t_Table2_c37_58 : NatCert :=
  (.leaf [0x190130262054045a081803616202510b021331021d298103])

private theorem ok_Table2_c37_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x200000006041200000003024123080900 8 t_Table2_c37_58 = true := by
  decide

private def t_Table2_c37_59 : NatCert :=
  (.leaf [0x291d510b041961024c405e035622382c04808102133102])

private theorem ok_Table2_c37_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x300000002404210010102120422080800 8 t_Table2_c37_59 = true := by
  decide

private def t_Table2_c37_60 : NatCert :=
  (.leaf [0x6201611902510b02291d81038076024c4022036e0802133102])

private theorem ok_Table2_c37_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x300404006000210010002020422080900 8 t_Table2_c37_60 = true := by
  decide

private def t_Table2_c37_61 : NatCert :=
  (.leaf [0x80626e03611902510b024c22021d298103407c02380e02133102])

private theorem ok_Table2_c37_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310004006000210010102020422084800 8 t_Table2_c37_61 = true := by
  decide

private def t_Table2_c37_62 : NatCert :=
  (.leaf [0x560e08032c22383e04807c760313196103510b021d298103303102, 0x62206e260418404c5e04])

private theorem ok_Table2_c37_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310404006404210014103124523084900 9 t_Table2_c37_62 = true := by
  decide

private def t_Table2_c37_63 : NatCert :=
  .branch 90 t_Table2_c37_61 t_Table2_c37_62

private theorem ok_Table2_c37_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310404006444210014103124523084900 9 t_Table2_c37_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x310404006000210014103124523084900)
    (m2 := 0x310004006000210010102020523084900)
    (m3 := 0x310004006000210010102020422084800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_61 ok_Table2_c37_62

private def t_Table2_c37_64 : NatCert :=
  .branch 84 t_Table2_c37_60 t_Table2_c37_63

private theorem ok_Table2_c37_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310404006445210014103124523084900 9 t_Table2_c37_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x310404006000210014103124523084900)
    (m2 := 0x300404006000210010002020423084900)
    (m3 := 0x300404006000210010002020422080900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_60 ok_Table2_c37_63

private def t_Table2_c37_65 : NatCert :=
  .branch 120 t_Table2_c37_59 t_Table2_c37_64

private theorem ok_Table2_c37_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x311404006445210014103124523084900 9 t_Table2_c37_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x300000006445210014103124523084900)
    (m2 := 0x300000002404210014103124523084900)
    (m3 := 0x300000002404210010102120423084900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_59 ok_Table2_c37_64

private def t_Table2_c37_66 : NatCert :=
  .branch 122 t_Table2_c37_58 t_Table2_c37_65

private theorem ok_Table2_c37_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x315404006445210014103124523084900 9 t_Table2_c37_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x200000006445210014103124523084900)
    (m2 := 0x200000006041200014103124523084900)
    (m3 := 0x200000006041200000003024123084900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_58 ok_Table2_c37_65

private def t_Table2_c37_67 : NatCert :=
  .branch 26 t_Table2_c37_57 t_Table2_c37_66

private theorem ok_Table2_c37_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x315404006445210014103124527084900 9 t_Table2_c37_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x315404006445210014103020420080800)
    (m2 := 0x315404006445210010002020420080800)
    (m3 := 0x315404002440210010002020420080800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_57 ok_Table2_c37_66

private def t_Table2_c37_68 : NatCert :=
  .branch 54 t_Table2_c37_56 t_Table2_c37_67

private theorem ok_Table2_c37_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x315404006445210014143124527084900 9 t_Table2_c37_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x315404006445210004002020527084900)
    (m2 := 0x315404006004200004002020422080800)
    (m3 := 0x304404006004200004002020422080800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_56 ok_Table2_c37_67

private def t_Table2_c37_69 : NatCert :=
  .branch 50 t_Table2_c37_55 t_Table2_c37_68

private theorem ok_Table2_c37_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x315404006445210014147124527084900 9 t_Table2_c37_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x315404006445210010000020027084900)
    (m2 := 0x315404006401210010000020027080800)
    (m3 := 0x210400006401210010000020027080800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_55 ok_Table2_c37_68

private def t_Table2_c37_70 : NatCert :=
  .branch 20 t_Table2_c37_54 t_Table2_c37_69

private theorem ok_Table2_c37_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x315404006445210014147124527184900 9 t_Table2_c37_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x315404006445210014147120422000800)
    (m2 := 0x315404006445210010042120422000800)
    (m3 := 0x315404002401210010042120422000800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_54 ok_Table2_c37_69

private def t_Table2_c37_71 : NatCert :=
  (.leaf [
    0x1d293903834f315b040f510b0381800256381a2c04224c405e04,
    0x712b1f47043713617d041925430704])

private theorem ok_Table2_c37_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb200200024842908903821a24a6088880 9 t_Table2_c37_71 = true := by
  decide

private def t_Table2_c37_72 : NatCert :=
  (.leaf [0x203e4a220436545a300456804c6204185e407c043839021d5102, 0x0826141a047a326e0e04])

private theorem ok_Table2_c37_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114004004445214014345004525104100 8 t_Table2_c37_72 = true := by
  decide

private def t_Table2_c37_73 : NatCert :=
  (.leaf [
    0x0e4a086e0456804c62047a5e407c041a181903370f3903471d5103,
    0x2c3638540426145a300420323e2204])

private theorem ok_Table2_c37_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140040044452148143c510452710c100 9 t_Table2_c37_73 = true := by
  decide

private def t_Table2_c37_74 : NatCert :=
  .branch 43 t_Table2_c37_72 t_Table2_c37_73

private theorem ok_Table2_c37_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140040044452148143c518452710c100 9 t_Table2_c37_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11400400444521481434500452510c100)
    (m2 := 0x114004004445214014345004525104100)
    (m3 := 0x114004004445214014345004525104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_72 ok_Table2_c37_73

private def t_Table2_c37_75 : NatCert :=
  (.leaf [0x140132303603807a7c76045e62024f31023981020b5102])

private theorem ok_Table2_c37_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x314400004400280000247000000100800 8 t_Table2_c37_75 = true := by
  decide

private def t_Table2_c37_76 : NatCert :=
  (.leaf [0x326e0e08042c3e222004405e4c36047a807c76044f3102398102510b02, 0x3856621404305a265404])

private theorem ok_Table2_c37_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x314404004445290014347104500104900 9 t_Table2_c37_76 = true := by
  decide

private def t_Table2_c37_77 : NatCert :=
  .branch 74 t_Table2_c37_75 t_Table2_c37_76

private theorem ok_Table2_c37_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x314404004445294014347104500104900 9 t_Table2_c37_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x314404004400280000247104500104900)
    (m2 := 0x314400004400280000247000000104900)
    (m3 := 0x314400004400280000247000000100800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_75 ok_Table2_c37_76

private def t_Table2_c37_78 : NatCert :=
  (.leaf [0x131f830371437d032b25310704143e62035622026e4a02813902807a7603])

private theorem ok_Table2_c37_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb24424004004004084202082480180080 8 t_Table2_c37_78 = true := by
  decide

private def t_Table2_c37_79 : NatCert :=
  (.leaf [0x311f135b047129470b041d7d838104623e140356224a03807a7603, 0x61390f43046e014f072b2504])

private theorem ok_Table2_c37_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb244240060840848842020a24a0188880 9 t_Table2_c37_79 = true := by
  decide

private def t_Table2_c37_80 : NatCert :=
  .branch 81 t_Table2_c37_78 t_Table2_c37_79

private theorem ok_Table2_c37_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb244240060842848842020a24a0188880 9 t_Table2_c37_80 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb244240040040040842020a24a0188880)
    (m2 := 0xb24424004004004084202082480188880)
    (m3 := 0xb24424004004004084202082480180080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_78 ok_Table2_c37_79

private def t_Table2_c37_81 : NatCert :=
  (.leaf [0x1d293981044f253107040f0b51034c185e40046214027c807603, 0x13470261437d37041f71835b04])

private theorem ok_Table2_c37_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb304200064802908902820220a1188880 9 t_Table2_c37_81 = true := by
  decide

private def t_Table2_c37_82 : NatCert :=
  (.leaf [
    0x717d610343370f39041d29510b045a26083004185e224004544a0e03,
    0x131f4703252b07034f83315b04])

private theorem ok_Table2_c37_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200200024c12848902830a64a108c980 9 t_Table2_c37_82 = true := by
  decide

private def t_Table2_c37_83 : NatCert :=
  (.leaf [
    0x387a223e04405e7c1804084a266e04070b02471d2981044c307603,
    0x2032145a04541a0e560483312b03])

private theorem ok_Table2_c37_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa144040004450148141070a4525104980 9 t_Table2_c37_83 = true := by
  decide

private def t_Table2_c37_84 : NatCert :=
  (.leaf [0x1d2939037c012201817d71035e406e034a54020b510f034c7602])

private theorem ok_Table2_c37_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x230424000401214010200020420008800 8 t_Table2_c37_84 = true := by
  decide

private def t_Table2_c37_85 : NatCert :=
  (.leaf [0x54205a3e045e624c034a266e0804391d29037a7c7603817d71030b510f03, 0x56381a0e0422401803])

private theorem ok_Table2_c37_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23442400444521401430002452500c900 9 t_Table2_c37_85 = true := by
  decide

private def t_Table2_c37_86 : NatCert :=
  .branch 20 t_Table2_c37_84 t_Table2_c37_85

private theorem ok_Table2_c37_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23442400444521401430002452510c900 9 t_Table2_c37_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x234424004445214014300020420008800)
    (m2 := 0x234424004445214010200020420008800)
    (m3 := 0x234424000401214010200020420008800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_84 ok_Table2_c37_85

private def t_Table2_c37_87 : NatCert :=
  (.leaf [0x1a18027a76025e62027c7d0214303203250702390f024f5b02])

private theorem ok_Table2_c37_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34400004480080000205002005108080 8 t_Table2_c37_87 = true := by
  decide

private def t_Table2_c37_88 : NatCert :=
  (.leaf [0x43254f07040f0b51031d293981045e18021a6202143032037a7c7603, 0x13835b1f04712b7d3704])

private theorem ok_Table2_c37_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200044802800802850a20a5188880 9 t_Table2_c37_88 = true := by
  decide

private def t_Table2_c37_89 : NatCert :=
  .branch 71 t_Table2_c37_87 t_Table2_c37_88

private theorem ok_Table2_c37_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344200044802808802850a20a5188880 9 t_Table2_c37_89 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344200044800800002050a20a5188880)
    (m2 := 0xa34400004480080000205002005108880)
    (m3 := 0x34400004480080000205002005108080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_87 ok_Table2_c37_88

private def t_Table2_c37_90 : NatCert :=
  (.leaf [0x30015a54180308070226206203257d020f39024f5b02])

private theorem ok_Table2_c37_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x200000040c1080000201006101008180 8 t_Table2_c37_90 = true := by
  decide

private def t_Table2_c37_91 : NatCert :=
  (.leaf [0x22017d017c54025e406e034c76022507020f39024f5b02])

private theorem ok_Table2_c37_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30404000481090010200002400008080 8 t_Table2_c37_91 = true := by
  decide

private def t_Table2_c37_92 : NatCert :=
  (.leaf [0x1a54383e042062266e044c3076037c7d024f2507030f39025a5b02, 0x32080e560422405e1804])

private theorem ok_Table2_c37_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x304040044c509001430500650500c180 9 t_Table2_c37_92 = true := by
  decide

private def t_Table2_c37_93 : NatCert :=
  .branch 20 t_Table2_c37_91 t_Table2_c37_92

private theorem ok_Table2_c37_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x304040044c509001430500650510c180 9 t_Table2_c37_93 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x304040044c5090014305002400008080)
    (m2 := 0x304040044c5090010200002400008080)
    (m3 := 0x30404000481090010200002400008080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_91 ok_Table2_c37_92

private def t_Table2_c37_94 : NatCert :=
  .branch 122 t_Table2_c37_90 t_Table2_c37_93

private theorem ok_Table2_c37_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x344040044c509001430500650510c180 9 t_Table2_c37_94 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x200000044c509001430500650510c180)
    (m2 := 0x200000040c108001430500650510c180)
    (m3 := 0x200000040c108000020100610510c180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_90 ok_Table2_c37_93

private def t_Table2_c37_95 : NatCert :=
  (.leaf [0x25430703134f835b041d293981040f0b51030830025a54180326206203, 0x1f01712b7d3704])

private theorem ok_Table2_c37_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa200200040c12800802810a61a1088980 9 t_Table2_c37_95 = true := by
  decide

private def t_Table2_c37_96 : NatCert :=
  (.leaf [0x4337390f04710b07034f5b51037d1d8381042201406e025e7c54034c7602, 0x2b291f2504])

private theorem ok_Table2_c37_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa304240004812900902800a24a0008880 9 t_Table2_c37_96 = true := by
  decide

private def t_Table2_c37_97 : NatCert :=
  (.leaf [0x25134f07047d1d8381040f0b5103380e1a03626e02224c02407c02, 0x4339370371292b1f04])

private theorem ok_Table2_c37_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa300240040002900903800a24a408c880 9 t_Table2_c37_97 = true := by
  decide

private def t_Table2_c37_98 : NatCert :=
  (.leaf [
    0x25434f070422383e0332080e6e0462564c030f0b5103291d398104,
    0x1a20263004712b831f04135b3703])

private theorem ok_Table2_c37_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa000240040842900843850a65a408c980 9 t_Table2_c37_98 = true := by
  decide

private def t_Table2_c37_99 : NatCert :=
  (.leaf [
    0x22405e18041a20623e043208266e040f0b5103291d3981044c307603,
    0x13835b1f04712b7d370438540e560425434f0704])

private theorem ok_Table2_c37_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa204240044852900943850a65a508c980 10 t_Table2_c37_99 = true := by
  decide

private def t_Table2_c37_100 : NatCert :=
  .branch 124 t_Table2_c37_98 t_Table2_c37_99

private theorem ok_Table2_c37_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa304240044852900943850a65a508c980 10 t_Table2_c37_100 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa000240044852900943850a65a508c980)
    (m2 := 0xa000240040842900943850a65a508c980)
    (m3 := 0xa000240040842900843850a65a508c980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_98 ok_Table2_c37_99

private def t_Table2_c37_101 : NatCert :=
  .branch 90 t_Table2_c37_97 t_Table2_c37_100

private theorem ok_Table2_c37_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa304240044c52900943850a65a508c980 10 t_Table2_c37_101 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa304240040002900943850a65a508c980)
    (m2 := 0xa300240040002900903800a25a508c980)
    (m3 := 0xa300240040002900903800a24a408c880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_97 ok_Table2_c37_100

private def t_Table2_c37_102 : NatCert :=
  .branch 20 t_Table2_c37_96 t_Table2_c37_101

private theorem ok_Table2_c37_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa304240044c52900943850a65a518c980 10 t_Table2_c37_102 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa304240044c52900943850a24a0008880)
    (m2 := 0xa304240044c52900902800a24a0008880)
    (m3 := 0xa304240004812900902800a24a0008880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_96 ok_Table2_c37_101

private def t_Table2_c37_103 : NatCert :=
  .branch 122 t_Table2_c37_95 t_Table2_c37_102

private theorem ok_Table2_c37_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344240044c52900943850a65a518c980 10 t_Table2_c37_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa200200044c52900943850a65a518c980)
    (m2 := 0xa200200040c12800943850a65a518c980)
    (m3 := 0xa200200040c12800802810a61a518c980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_95 ok_Table2_c37_102

private def t_Table2_c37_104 : NatCert :=
  .branch 71 t_Table2_c37_94 t_Table2_c37_103

private theorem ok_Table2_c37_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344240044c52908943850a65a518c980 10 t_Table2_c37_104 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344240044c50900143050a65a518c980)
    (m2 := 0xa344040044c509001430500650510c980)
    (m3 := 0x344040044c509001430500650510c180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_94 ok_Table2_c37_103

private def t_Table2_c37_105 : NatCert :=
  .branch 74 t_Table2_c37_89 t_Table2_c37_104

private theorem ok_Table2_c37_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344240044c52948943850a65a518c980 10 t_Table2_c37_105 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344240044802808802850a65a518c980)
    (m2 := 0xa344200044802808802850a20a518c980)
    (m3 := 0xa344200044802808802850a20a5188880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_89 ok_Table2_c37_104

private def t_Table2_c37_106 : NatCert :=
  .branch 49 t_Table2_c37_86 t_Table2_c37_105

private theorem ok_Table2_c37_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344240044c52948943870a65a518c980 10 t_Table2_c37_106 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344240044c529481430002452518c980)
    (m2 := 0xa3442400444521401430002452510c900)
    (m3 := 0x23442400444521401430002452510c900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_86 ok_Table2_c37_105

private def t_Table2_c37_107 : NatCert :=
  .branch 97 t_Table2_c37_83 t_Table2_c37_106

private theorem ok_Table2_c37_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa344240064c52948943870a65a518c980 10 t_Table2_c37_107 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa344040004450148943870a65a518c980)
    (m2 := 0xa144040004450148141070a65a518c980)
    (m3 := 0xa144040004450148141070a4525104980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_83 ok_Table2_c37_106

private def t_Table2_c37_108 : NatCert :=
  .branch 128 t_Table2_c37_82 t_Table2_c37_107

private theorem ok_Table2_c37_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb344240064c52948943870a65a518c980 10 t_Table2_c37_108 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200200064c52948943870a65a518c980)
    (m2 := 0x8200200024c12848943870a65a518c980)
    (m3 := 0x8200200024c12848902830a65a518c980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_82 ok_Table2_c37_107

private def t_Table2_c37_109 : NatCert :=
  .branch 44 t_Table2_c37_81 t_Table2_c37_108

private theorem ok_Table2_c37_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb344240064c52948943871a65a518c980 10 t_Table2_c37_109 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb344240064c52948902820220a118c980)
    (m2 := 0xb344240064802908902820220a1188880)
    (m3 := 0xb304200064802908902820220a1188880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_81 ok_Table2_c37_108

private def t_Table2_c37_110 : NatCert :=
  .branch 54 t_Table2_c37_80 t_Table2_c37_109

private theorem ok_Table2_c37_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb344240064c52948943c71a65a518c980 10 t_Table2_c37_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb344240064c52948842020a25a518c980)
    (m2 := 0xb344240060842848842020a24a0188880)
    (m3 := 0xb244240060842848842020a24a0188880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_80 ok_Table2_c37_109

private def t_Table2_c37_111 : NatCert :=
  .branch 25 t_Table2_c37_77 t_Table2_c37_110

private theorem ok_Table2_c37_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb344240064c52948943c71a65a718c980 10 t_Table2_c37_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb344240064c52948943c7104500104900)
    (m2 := 0xb344240064c5294014347104500104900)
    (m3 := 0xb34404004445294014347104500104900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_77 ok_Table2_c37_110

private def t_Table2_c37_112 : NatCert :=
  .branch 119 t_Table2_c37_74 t_Table2_c37_111

private theorem ok_Table2_c37_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb34c240064c52948943c71a65a718c980 10 t_Table2_c37_112 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1140040064c52948943c71a65a718c980)
    (m2 := 0x1140040044452148143c71a65a718c980)
    (m3 := 0x1140040044452148143c518452718c980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_74 ok_Table2_c37_111

private def t_Table2_c37_113 : NatCert :=
  .branch 120 t_Table2_c37_71 t_Table2_c37_112

private theorem ok_Table2_c37_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35c240064c52948943c71a65a718c980 10 t_Table2_c37_113 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb200200064c52948943c71a65a718c980)
    (m2 := 0xb200200024842908943c71a65a718c980)
    (m3 := 0xb200200024842908903821a24a718c980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_71 ok_Table2_c37_112

private def t_Table2_c37_114 : NatCert :=
  .branch 73 t_Table2_c37_70 t_Table2_c37_113

private theorem ok_Table2_c37_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35c240064c52968943c71a65a718c980 10 t_Table2_c37_114 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb35c240064452100141471a65a718c980)
    (m2 := 0xb1540400644521001414712452718c980)
    (m3 := 0x315404006445210014147124527184900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_70 ok_Table2_c37_113

private def t_Table2_c37_115 : NatCert :=
  .branch 68 t_Table2_c37_53 t_Table2_c37_114

private theorem ok_Table2_c37_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35c240064c52969943c71a65a718c980 10 t_Table2_c37_115 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb35c240064c02928002c31a65a718c980)
    (m2 := 0xb34c200024802928002c31a24a318c980)
    (m3 := 0xa34c200024802928002c31a24a318c880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_53 ok_Table2_c37_114

private def t_Table2_c37_116 : NatCert :=
  .branch 80 t_Table2_c37_44 t_Table2_c37_115

private theorem ok_Table2_c37_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35c240064c53969943c71a65a718c980 10 t_Table2_c37_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb35c240024800028803c71a65a718c980)
    (m2 := 0xb30c200024800028803c30a21a718c980)
    (m3 := 0xb30c200024800028803c30a21a7088880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_44 ok_Table2_c37_115

private def t_Table2_c37_117 : NatCert :=
  .branch 13 t_Table2_c37_41 t_Table2_c37_116

private theorem ok_Table2_c37_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35c240064c53969943c71a65a718e980 10 t_Table2_c37_117 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb35c240064c53969943c71a6505100100)
    (m2 := 0xb35c240064c5396994345106505100100)
    (m3 := 0xb35c24006445314194345106505100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_41 ok_Table2_c37_116

private def t_Table2_c37_118 : NatCert :=
  .branch 116 t_Table2_c37_22 t_Table2_c37_117

private theorem ok_Table2_c37_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35d240064c53969943c71a65a718e980 10 t_Table2_c37_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa308200024c53969943c71a65a718e980)
    (m2 := 0xa308200020c12829843c71a65a718e980)
    (m3 := 0xa308200020c12829842c30a21a718e980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_22 ok_Table2_c37_117

private def t_Table2_c37_119 : NatCert :=
  .branch 92 t_Table2_c37_17 t_Table2_c37_118

private theorem ok_Table2_c37_119 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35d240065c53969943c71a65a718e980 10 t_Table2_c37_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb35d200020012829943c71a65a718e980)
    (m2 := 0xa30d200020012829802c31a65a718e980)
    (m3 := 0xa30d200020012829802c31a60a308a980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_17 ok_Table2_c37_118

private def t_Table2_c37_120 : NatCert :=
  .branch 114 t_Table2_c37_6 t_Table2_c37_119

private theorem ok_Table2_c37_120 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35d640065c53969943c71a65a718e980 10 t_Table2_c37_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb248000025c53969943c71a65a718e980)
    (m2 := 0xb248000024c03928903c71a65a718e980)
    (m3 := 0xb248000024c03928902860a64a318e980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c37_6 ok_Table2_c37_119

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_37`. -/
theorem Table2_132_chunk_37 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb35d640065c53969943c71a65a718e980 10 c = true :=
  ⟨t_Table2_c37_120, ok_Table2_c37_120⟩

end ForbiddenDifferences
