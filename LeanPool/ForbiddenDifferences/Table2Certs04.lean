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
# Branch-and-Bound Certificates for Table2 (Part 4)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c9_0 : NatCert :=
  (.leaf [0x4a5444034361274f043d4965670422404c5e04090f0305042d1b571d04, 0x2c01])

private theorem ok_Table2_c9_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2409096192000308428008228 7 t_Table2_c9_0 = true := by
  decide

private def t_Table2_c9_1 : NatCert :=
  (.leaf [0x302602274f02651d02203e025e1802])

private theorem ok_Table2_c9_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2040008000400100c121000000 6 t_Table2_c9_1 = true := by
  decide

private def t_Table2_c9_2 : NatCert :=
  (.leaf [0x27611b4f042d43496704091503050413651d03203026033d3e025e1802])

private theorem ok_Table2_c9_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240008208600120c129280228 7 t_Table2_c9_2 = true := by
  decide

private def t_Table2_c9_3 : NatCert :=
  .branch 15 t_Table2_c9_1 t_Table2_c9_2

private theorem ok_Table2_c9_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240008208600120c129288228 7 t_Table2_c9_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa240008208600120c121000000)
    (m2 := 0xa240008200400100c121000000)
    (m3 := 0x2040008000400100c121000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_1 ok_Table2_c9_2

private def t_Table2_c9_4 : NatCert :=
  (.leaf [0x0f49023d674361041509030504302002185e021a3802])

private theorem ok_Table2_c9_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x82400002082101000105208228 6 t_Table2_c9_4 = true := by
  decide

private def t_Table2_c9_5 : NatCert :=
  (.leaf [0x0f670349042d09432704151b0557043d61136504302002185e021a3802])

private theorem ok_Table2_c9_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240800208210120810d288228 7 t_Table2_c9_5 = true := by
  decide

private def t_Table2_c9_6 : NatCert :=
  .branch 29 t_Table2_c9_4 t_Table2_c9_5

private theorem ok_Table2_c9_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa240800208210120812d288228 7 t_Table2_c9_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2408002082101000105208228)
    (m2 := 0xa2408002082101000105208228)
    (m3 := 0x82400002082101000105208228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_4 ok_Table2_c9_5

private def t_Table2_c9_7 : NatCert :=
  (.leaf [0x1365021d57020503021a62025e1802303202])

private theorem ok_Table2_c9_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24408000000005000025080028 6 t_Table2_c9_7 = true := by
  decide

private def t_Table2_c9_8 : NatCert :=
  (.leaf [0x0f615767043d65134f0409150305042d1b271d041a62025e1802303202])

private theorem ok_Table2_c9_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa640808000200520802d288228 7 t_Table2_c9_8 = true := by
  decide

private def t_Table2_c9_9 : NatCert :=
  .branch 67 t_Table2_c9_7 t_Table2_c9_8

private theorem ok_Table2_c9_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa640808008200520802d288228 7 t_Table2_c9_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa640800000000520802d288228)
    (m2 := 0x24408000000005000025080228)
    (m3 := 0x24408000000005000025080028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_7 ok_Table2_c9_8

private def t_Table2_c9_10 : NatCert :=
  (.leaf [0x1a2c54033e5c22200426446238045a32300804274f02185e404c04651d02])

private theorem ok_Table2_c9_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2454109011410510c525000100 7 t_Table2_c9_10 = true := by
  decide

private def t_Table2_c9_11 : NatCert :=
  (.leaf [0x3d032703156743490409614f13046505022d571d03225e404c04325a02])

private theorem ok_Table2_c9_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2448092092004208420280228 7 t_Table2_c9_11 = true := by
  decide

private def t_Table2_c9_12 : NatCert :=
  (.leaf [0x325c2203205a3e540426443862045e30404c0418080e0315014f136503])

private theorem ok_Table2_c9_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24541090114105004501284100 7 t_Table2_c9_12 = true := by
  decide

private def t_Table2_c9_13 : NatCert :=
  (.leaf [0x15434f270462610254013d036749045e18404c04091b57050465131d03])

private theorem ok_Table2_c9_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6409092092000008029280228 7 t_Table2_c9_13 = true := by
  decide

private def t_Table2_c9_14 : NatCert :=
  (.leaf [0x2c3002541802084402674902055702651302])

private theorem ok_Table2_c9_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0009002100001100001080120 6 t_Table2_c9_14 = true := by
  decide

private def t_Table2_c9_15 : NatCert :=
  (.leaf [0x2240026749020557024c62026513020801])

private theorem ok_Table2_c9_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4008012010000000400080120 6 t_Table2_c9_15 = true := by
  decide

private def t_Table2_c9_16 : NatCert :=
  (.leaf [0x2c305a20043e44623804225e404c04180e0803674902055702651302])

private theorem ok_Table2_c9_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4448012114101100501084120 7 t_Table2_c9_16 = true := by
  decide

private def t_Table2_c9_17 : NatCert :=
  .branch 84 t_Table2_c9_15 t_Table2_c9_16

private theorem ok_Table2_c9_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4449012114101100501084120 7 t_Table2_c9_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4008012014101100501084120)
    (m2 := 0xa4008012010000000401084120)
    (m3 := 0xa4008012010000000400080120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_15 ok_Table2_c9_16

private def t_Table2_c9_18 : NatCert :=
  .branch 92 t_Table2_c9_14 t_Table2_c9_17

private theorem ok_Table2_c9_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4549012114101100501084120 7 t_Table2_c9_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa0009002114101100501084120)
    (m2 := 0xa0009002100001100501084120)
    (m3 := 0xa0009002100001100001080120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_14 ok_Table2_c9_17

private def t_Table2_c9_19 : NatCert :=
  (.leaf [0x3e5c22035a20300354264438042c080e035e40184c04626102651d02])

private theorem ok_Table2_c9_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26541010114101104521004100 7 t_Table2_c9_19 = true := by
  decide

private def t_Table2_c9_20 : NatCert :=
  (.leaf [0x436749033d4f651304090305031b571d03616202224c4003380e02])

private theorem ok_Table2_c9_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6008092092100000428084228 7 t_Table2_c9_20 = true := by
  decide

private def t_Table2_c9_21 : NatCert :=
  (.leaf [0x4f6513033d434967040305021b571d036162025c4c224004090802])

private theorem ok_Table2_c9_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6108092092000000428080328 7 t_Table2_c9_21 = true := by
  decide

private def t_Table2_c9_22 : NatCert :=
  (.leaf [0x654f1361046244023d436749043001080e02090305031b571d03])

private theorem ok_Table2_c9_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6008082182001000028084328 7 t_Table2_c9_22 = true := by
  decide

private def t_Table2_c9_23 : NatCert :=
  (.leaf [0x3e624438043d4367490426202c3004080e1803090305031b571d03, 0x404c5e5c044f65136104])

private theorem ok_Table2_c9_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6508092196101104129084328 8 t_Table2_c9_23 = true := by
  decide

private def t_Table2_c9_24 : NatCert :=
  .branch 34 t_Table2_c9_22 t_Table2_c9_23

private theorem ok_Table2_c9_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6508092196101104529084328 8 t_Table2_c9_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6508092196101000028084328)
    (m2 := 0xa6508082182001000028084328)
    (m3 := 0xa6008082182001000028084328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_22 ok_Table2_c9_23

private def t_Table2_c9_25 : NatCert :=
  .branch 84 t_Table2_c9_21 t_Table2_c9_24

private theorem ok_Table2_c9_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6509092196101104529084328 8 t_Table2_c9_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6108092096101104529084328)
    (m2 := 0xa6108092092000000429084328)
    (m3 := 0xa6108092092000000428080328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_21 ok_Table2_c9_24

private def t_Table2_c9_26 : NatCert :=
  .branch 90 t_Table2_c9_20 t_Table2_c9_25

private theorem ok_Table2_c9_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6549092196101104529084328 8 t_Table2_c9_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6008092196101104529084328)
    (m2 := 0xa6008092092100000529084328)
    (m3 := 0xa6008092092100000428084228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_20 ok_Table2_c9_25

private def t_Table2_c9_27 : NatCert :=
  .branch 21 t_Table2_c9_19 t_Table2_c9_26

private theorem ok_Table2_c9_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6549092196101104529284328 8 t_Table2_c9_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6549092196101104521004100)
    (m2 := 0xa6549090114101104521004100)
    (m3 := 0x26541010114101104521004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_19 ok_Table2_c9_26

private def t_Table2_c9_28 : NatCert :=
  .branch 39 t_Table2_c9_18 t_Table2_c9_27

private theorem ok_Table2_c9_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909219610110c529284328 8 t_Table2_c9_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6549092196101100501084328)
    (m2 := 0xa6549012114101100501084120)
    (m3 := 0xa4549012114101100501084120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_18 ok_Table2_c9_27

private def t_Table2_c9_29 : NatCert :=
  .branch 50 t_Table2_c9_13 t_Table2_c9_28

private theorem ok_Table2_c9_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909219610510c529284328 8 t_Table2_c9_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6549092092000008029284328)
    (m2 := 0xa6409092092000008029280228)
    (m3 := 0xa6409092092000008029280228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_13 ok_Table2_c9_28

private def t_Table2_c9_30 : NatCert :=
  .branch 45 t_Table2_c9_12 t_Table2_c9_29

private theorem ok_Table2_c9_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909219610530c529284328 8 t_Table2_c9_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6549092194105004501284328)
    (m2 := 0xa4541090114105004501284100)
    (m3 := 0x24541090114105004501284100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_12 ok_Table2_c9_29

private def t_Table2_c9_31 : NatCert :=
  .branch 26 t_Table2_c9_11 t_Table2_c9_30

private theorem ok_Table2_c9_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909219610530c52d284328 8 t_Table2_c9_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6549092196105208420280228)
    (m2 := 0xa6549092092004208420280228)
    (m3 := 0xa2448092092004208420280228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_11 ok_Table2_c9_30

private def t_Table2_c9_32 : NatCert :=
  .branch 15 t_Table2_c9_10 t_Table2_c9_31

private theorem ok_Table2_c9_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909219610530c52d28c328 8 t_Table2_c9_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa654909219610530c525000100)
    (m2 := 0xa654909211410510c525000100)
    (m3 := 0x2454109011410510c525000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_10 ok_Table2_c9_31

private def t_Table2_c9_33 : NatCert :=
  .branch 74 t_Table2_c9_9 t_Table2_c9_32

private theorem ok_Table2_c9_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654909619610530c52d28c328 8 t_Table2_c9_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa640808008200530c52d28c328)
    (m2 := 0xa640808008200520802d28c328)
    (m3 := 0xa640808008200520802d288228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_9 ok_Table2_c9_32

private def t_Table2_c9_34 : NatCert :=
  .branch 80 t_Table2_c9_6 t_Table2_c9_33

private theorem ok_Table2_c9_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654919619610530c52d28c328 8 t_Table2_c9_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa240800208210530c52d28c328)
    (m2 := 0xa240800208210120812d28c328)
    (m3 := 0xa240800208210120812d288228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_6 ok_Table2_c9_33

private def t_Table2_c9_35 : NatCert :=
  .branch 86 t_Table2_c9_3 t_Table2_c9_34

private theorem ok_Table2_c9_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654d19619610530c52d28c328 8 t_Table2_c9_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa240008209610530c52d28c328)
    (m2 := 0xa240008208600120c12d28c328)
    (m3 := 0xa240008208600120c129288228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_3 ok_Table2_c9_34

private def t_Table2_c9_36 : NatCert :=
  .branch 20 t_Table2_c9_0 t_Table2_c9_35

private theorem ok_Table2_c9_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654d19619610530c52d38c328 8 t_Table2_c9_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa654d196196105308428008228)
    (m2 := 0xa654d196192000308428008228)
    (m3 := 0xa2409096192000308428008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c9_0 ok_Table2_c9_35

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_9`. -/
theorem Table2_104_chunk_9 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa654d19619610530c52d38c328 8 c = true :=
  ⟨t_Table2_c9_36, ok_Table2_c9_36⟩

private def t_Table2_c10_0 : NatCert :=
  (.leaf [0x50564a22045c3e14620411054b57041d3b6513045d51630b040d032b03, 0x29172303])

private theorem ok_Table2_c10_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c30c30c0048000a0c209a2828 7 t_Table2_c10_0 = true := by
  decide

private def t_Table2_c10_1 : NatCert :=
  (.leaf [0x173b0229236513041105574b041d51630b040d032b032c08302604541802])

private theorem ok_Table2_c10_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x280092080008011a48218a2928 7 t_Table2_c10_1 = true := by
  decide

private def t_Table2_c10_2 : NatCert :=
  (.leaf [0x17230251635d5704293b1365041d110d0b044b050303621402184c5e4004])

private theorem ok_Table2_c10_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c6082180108000208219a2828 7 t_Table2_c10_2 = true := by
  decide

private def t_Table2_c10_3 : NatCert :=
  (.leaf [0x231157031d3b650329175d0b046201224c4003381a0e03])

private theorem ok_Table2_c10_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24208010010900020c24824800 6 t_Table2_c10_3 = true := by
  decide

private def t_Table2_c10_4 : NatCert :=
  (.leaf [0x29050b5d0417231113043b0d652b04636202381a0e034c224003, 0x1d514b5704])

private theorem ok_Table2_c10_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c2082180109000a0c248a6820 7 t_Table2_c10_4 = true := by
  decide

private def t_Table2_c10_5 : NatCert :=
  .branch 3 t_Table2_c10_3 t_Table2_c10_4

private theorem ok_Table2_c10_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c2082180109000a0c248a6828 7 t_Table2_c10_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c2082180109000a0c24824800)
    (m2 := 0x2c208218010900020c24824800)
    (m3 := 0x2c208010010900020c24824800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_3 ok_Table2_c10_4

private def t_Table2_c10_6 : NatCert :=
  (.leaf [0x293b024b515d570417230565041d63110b040d032b034a224c40045e5402])

private theorem ok_Table2_c10_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2860921c0108000a0c20822828 7 t_Table2_c10_6 = true := by
  decide

private def t_Table2_c10_7 : NatCert :=
  (.leaf [0x504a54032638620322323e2004561a0e0804304c405e04635702032b02])

private theorem ok_Table2_c10_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc40d114014105084504004108 7 t_Table2_c10_7 = true := by
  decide

private def t_Table2_c10_8 : NatCert :=
  (.leaf [0x4a50220356540e380426320830041a203e62044c40185e0411014b0302])

private theorem ok_Table2_c10_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x440511c014105004505024108 7 t_Table2_c10_8 = true := by
  decide

private def t_Table2_c10_9 : NatCert :=
  (.leaf [0x62013b012b03020832024c4002630b02])

private theorem ok_Table2_c10_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000010010804080000000908 6 t_Table2_c10_9 = true := by
  decide

private def t_Table2_c10_10 : NatCert :=
  (.leaf [0x302002185e023b012b03021a3802630b02])

private theorem ok_Table2_c10_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400000000901080105000808 6 t_Table2_c10_10 = true := by
  decide

private def t_Table2_c10_11 : NatCert :=
  (.leaf [0x564a0e380432263008041a62203e0418404c5e043b012b0302630b02])

private theorem ok_Table2_c10_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404014014905084105004908 7 t_Table2_c10_11 = true := by
  decide

private def t_Table2_c10_12 : NatCert :=
  .branch 80 t_Table2_c10_10 t_Table2_c10_11

private theorem ok_Table2_c10_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc404114014905084105004908 7 t_Table2_c10_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8400000000905084105004908)
    (m2 := 0x8400000000901080105004908)
    (m3 := 0x8400000000901080105000808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_10 ok_Table2_c10_11

private def t_Table2_c10_13 : NatCert :=
  .branch 84 t_Table2_c10_9 t_Table2_c10_12

private theorem ok_Table2_c10_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc405114014905084105004908 7 t_Table2_c10_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xc000010014905084105004908)
    (m2 := 0xc000010010804080005004908)
    (m3 := 0xc000010010804080000000908) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_9 ok_Table2_c10_12

private def t_Table2_c10_14 : NatCert :=
  (.leaf [0x11054b5704630b5d033b1d6513040d032b035e18023020021a3802])

private theorem ok_Table2_c10_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x286080080009010801250a2828 7 t_Table2_c10_14 = true := by
  decide

private def t_Table2_c10_15 : NatCert :=
  (.leaf [0x635d5751041d3b6513040b0511030d032b035e62021a1802303202])

private theorem ok_Table2_c10_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c6082000008050800250a2828 7 t_Table2_c10_15 = true := by
  decide

private def t_Table2_c10_16 : NatCert :=
  (.leaf [0x635d5751040e38021d3b6513041a20543e040b051103263208030d032b03])

private theorem ok_Table2_c10_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x282092000049040841240a6928 7 t_Table2_c10_16 = true := by
  decide

private def t_Table2_c10_17 : NatCert :=
  (.leaf [0x560e38031a543e200432263008044b050222185e400413010d2b02])

private theorem ok_Table2_c10_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x405008014105084505086120 7 t_Table2_c10_17 = true := by
  decide

private def t_Table2_c10_18 : NatCert :=
  (.leaf [0x5d51574b04263032080411050b035e182240041d3b6513040d032b03, 0x38560e54041a203e6204])

private theorem ok_Table2_c10_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2460d2080149050845250a6928 8 t_Table2_c10_18 = true := by
  decide

private def t_Table2_c10_19 : NatCert :=
  .branch 99 t_Table2_c10_17 t_Table2_c10_18

private theorem ok_Table2_c10_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d2080149050845250a6928 8 t_Table2_c10_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4050080149050845250a6928)
    (m2 := 0x4050080141050845250a6928)
    (m3 := 0x405008014105084505086128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_17 ok_Table2_c10_18

private def t_Table2_c10_20 : NatCert :=
  .branch 76 t_Table2_c10_16 t_Table2_c10_19

private theorem ok_Table2_c10_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d2180149050845250a6928 8 t_Table2_c10_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c2092000049050845250a6928)
    (m2 := 0x282092000049040841240a6928)
    (m3 := 0x282092000049040841240a6928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_16 ok_Table2_c10_19

private def t_Table2_c10_21 : NatCert :=
  .branch 74 t_Table2_c10_15 t_Table2_c10_20

private theorem ok_Table2_c10_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d21c0149050845250a6928 8 t_Table2_c10_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c6082000008050845250a6928)
    (m2 := 0x2c6082000008050800250a6928)
    (m3 := 0x2c6082000008050800250a2828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_15 ok_Table2_c10_20

private def t_Table2_c10_22 : NatCert :=
  .branch 80 t_Table2_c10_14 t_Table2_c10_21

private theorem ok_Table2_c10_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d31c0149050845250a6928 8 t_Table2_c10_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x286080080009050845250a6928)
    (m2 := 0x286080080009010801250a6928)
    (m3 := 0x286080080009010801250a2828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_14 ok_Table2_c10_21

private def t_Table2_c10_23 : NatCert :=
  .branch 35 t_Table2_c10_13 t_Table2_c10_22

private theorem ok_Table2_c10_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d31c014905084d250a6928 8 t_Table2_c10_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c60d31c014905084105006928)
    (m2 := 0x2c605114014905084105004908)
    (m3 := 0xc405114014905084105004908) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_13 ok_Table2_c10_22

private def t_Table2_c10_24 : NatCert :=
  .branch 41 t_Table2_c10_8 t_Table2_c10_23

private theorem ok_Table2_c10_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d31c0149050a4d250a6928 8 t_Table2_c10_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c60d31c0141050045050a6928)
    (m2 := 0x2c40511c014105004505024108)
    (m3 := 0x440511c014105004505024108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_8 ok_Table2_c10_23

private def t_Table2_c10_25 : NatCert :=
  .branch 23 t_Table2_c10_7 t_Table2_c10_24

private theorem ok_Table2_c10_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d31c0149050a4d258a6928 8 t_Table2_c10_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c60d31c014905084504004108)
    (m2 := 0x2c60d314014105084504004108)
    (m3 := 0xc40d114014105084504004108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_7 ok_Table2_c10_24

private def t_Table2_c10_26 : NatCert :=
  .branch 20 t_Table2_c10_6 t_Table2_c10_25

private theorem ok_Table2_c10_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c60d31c0149050a4d259a6928 8 t_Table2_c10_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c60d31c0149050a0c20822828)
    (m2 := 0x2c60d31c0108000a0c20822828)
    (m3 := 0x2860921c0108000a0c20822828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_6 ok_Table2_c10_25

private def t_Table2_c10_27 : NatCert :=
  .branch 90 t_Table2_c10_5 t_Table2_c10_26

private theorem ok_Table2_c10_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64d31c0149050a4d259a6928 8 t_Table2_c10_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c2082180149050a4d259a6928)
    (m2 := 0x2c2082180109000a0d259a6928)
    (m3 := 0x2c2082180109000a0c248a6828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_5 ok_Table2_c10_26

private def t_Table2_c10_28 : NatCert :=
  .branch 44 t_Table2_c10_2 t_Table2_c10_27

private theorem ok_Table2_c10_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c64d31c0149051a4d259a6928 8 t_Table2_c10_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c64d31c0108000208219a6928)
    (m2 := 0x2c6082180108000208219a2828)
    (m3 := 0x2c6082180108000208219a2828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_2 ok_Table2_c10_27

private def t_Table2_c10_29 : NatCert :=
  .branch 92 t_Table2_c10_1 t_Table2_c10_28

private theorem ok_Table2_c10_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c74d31c0149051a4d259a6928 8 t_Table2_c10_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x280092080149051a4d259a6928)
    (m2 := 0x280092080008011a4d259a6928)
    (m3 := 0x280092080008011a48218a2928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_1 ok_Table2_c10_28

private def t_Table2_c10_30 : NatCert :=
  .branch 54 t_Table2_c10_0 t_Table2_c10_29

private theorem ok_Table2_c10_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c74d31c0149451a4d259a6928 8 t_Table2_c10_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2c74d31c0048000a0d259a6928)
    (m2 := 0x2c30c30c0048000a0c209a2828)
    (m3 := 0x2c30c30c0048000a0c209a2828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c10_0 ok_Table2_c10_29

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_10`. -/
theorem Table2_104_chunk_10 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2c74d31c0149451a4d259a6928 8 c = true :=
  ⟨t_Table2_c10_30, ok_Table2_c10_30⟩

private def t_Table2_c11_0 : NatCert :=
  (.leaf [0x094f6103150f670304115902494a02505a3203224c5e03])

private theorem ok_Table2_c11_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x82460196000004000400228208 6 t_Table2_c11_0 = true := by
  decide

private def t_Table2_c11_1 : NatCert :=
  (.leaf [0x2709154f040f67031f040b63115904494a02505a3203224c5e03, 0x6139332d04])

private theorem ok_Table2_c11_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a46019600020c208480228a08 7 t_Table2_c11_1 = true := by
  decide

private def t_Table2_c11_2 : NatCert :=
  .branch 41 t_Table2_c11_0 t_Table2_c11_1

private theorem ok_Table2_c11_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a46019600020c228480228a08 7 t_Table2_c11_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a460196000004000400228a08)
    (m2 := 0x8a460196000004000400228208)
    (m3 := 0x82460196000004000400228208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_0 ok_Table2_c11_1

private def t_Table2_c11_3 : NatCert :=
  (.leaf [0x0b01112d023927334f04636202224c02380e02])

private theorem ok_Table2_c11_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc000090000308208400024800 6 t_Table2_c11_3 = true := by
  decide

private def t_Table2_c11_4 : NatCert :=
  (.leaf [0x3862022d496703042761094f041b1563110439330b29040f0e02224c02])

private theorem ok_Table2_c11_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e00009200030822840822ca08 7 t_Table2_c11_4 = true := by
  decide

private def t_Table2_c11_5 : NatCert :=
  .branch 31 t_Table2_c11_3 t_Table2_c11_4

private theorem ok_Table2_c11_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e00009200030822848822ca08 7 t_Table2_c11_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e000092000308208400024a08)
    (m2 := 0x8e000090000308208400024800)
    (m3 := 0xc000090000308208400024800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_3 ok_Table2_c11_4

private def t_Table2_c11_6 : NatCert :=
  (.leaf [0x154f091b041f0f6703040b115903272d392904636162035e1802])

private theorem ok_Table2_c11_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e420080000200228089228a08 6 t_Table2_c11_6 = true := by
  decide

private def t_Table2_c11_7 : NatCert :=
  (.leaf [0x2d610903391b1511040f1f670304494f590363270b2904624c025e185403])

private theorem ok_Table2_c11_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e421092000200228089228a08 7 t_Table2_c11_7 = true := by
  decide

private def t_Table2_c11_8 : NatCert :=
  .branch 74 t_Table2_c11_6 t_Table2_c11_7

private theorem ok_Table2_c11_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e421096000200228089228a08 7 t_Table2_c11_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e420080000200228089228a08)
    (m2 := 0x8e420080000200228089228a08)
    (m3 := 0x8e420080000200228089228a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_6 ok_Table2_c11_7

private def t_Table2_c11_9 : NatCert :=
  (.leaf [0x3020025e180261012d29023638025901])

private theorem ok_Table2_c11_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2420000000141220101000000 6 t_Table2_c11_9 = true := by
  decide

private def t_Table2_c11_10 : NatCert :=
  (.leaf [0x0f1b6109041f674903042d273329040b63115904203002365e1803393802])

private theorem ok_Table2_c11_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420002000349228189028a08 7 t_Table2_c11_10 = true := by
  decide

private def t_Table2_c11_11 : NatCert :=
  .branch 21 t_Table2_c11_9 t_Table2_c11_10

private theorem ok_Table2_c11_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420002000349228189228a08 7 t_Table2_c11_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a420002000349220101000000)
    (m2 := 0x8a420000000141220101000000)
    (m3 := 0x2420000000141220101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_9 ok_Table2_c11_10

private def t_Table2_c11_12 : NatCert :=
  (.leaf [0x4a54260314560e5c0420623e440436082c3004090302224c5e18041f5902])

private theorem ok_Table2_c11_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4525014104041104581104308 7 t_Table2_c11_12 = true := by
  decide

private def t_Table2_c11_13 : NatCert :=
  (.leaf [0x6162021b094f15041430020f1f670304365e1803630b115904272d332904])

private theorem ok_Table2_c11_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e420080000049228089328a08 7 t_Table2_c11_13 = true := by
  decide

private def t_Table2_c11_14 : NatCert :=
  (.leaf [0x2026026256145c0408362c300438543e4404224c5e1804276329034f5902])

private theorem ok_Table2_c11_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xc52509010414112c501100100 7 t_Table2_c11_14 = true := by
  decide

private def t_Table2_c11_15 : NatCert :=
  (.leaf [0x5c015e4c1803440162610229015901])

private theorem ok_Table2_c11_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6520010100000020001000000 6 t_Table2_c11_15 = true := by
  decide

private def t_Table2_c11_16 : NatCert :=
  (.leaf [0x38565c0e04224c5e18045420443e0436263008046261022d29025901])

private theorem ok_Table2_c11_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6525010104141224501004100 7 t_Table2_c11_16 = true := by
  decide

private def t_Table2_c11_17 : NatCert :=
  .branch 44 t_Table2_c11_15 t_Table2_c11_16

private theorem ok_Table2_c11_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6525010104141324501004100 7 t_Table2_c11_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x6525010100000020001004100)
    (m2 := 0x6520010100000020001000000)
    (m3 := 0x6520010100000020001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_15 ok_Table2_c11_16

private def t_Table2_c11_18 : NatCert :=
  (.leaf [0x1b614f032d490367046311590327330b2904090802184c5e03563802])

private theorem ok_Table2_c11_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a424092000108228009020b08 7 t_Table2_c11_18 = true := by
  decide

private def t_Table2_c11_19 : NatCert :=
  (.leaf [0x62145c03560e2c0804221802364c5e300438543e440459011f496703])

private theorem ok_Table2_c11_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84525012104141100481104100 7 t_Table2_c11_19 = true := by
  decide

private def t_Table2_c11_20 : NatCert :=
  (.leaf [0x0961021f6703031b494f032d332903630b5911044c5e1803300802])

private theorem ok_Table2_c11_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420092000009220089020b08 7 t_Table2_c11_20 = true := by
  decide

private def t_Table2_c11_21 : NatCert :=
  (.leaf [0x362c3003140e5c031b61094f041f496703042d3329030b63591104, 0x4c5e221804])

private theorem ok_Table2_c11_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a520092000049320489124a08 7 t_Table2_c11_21 = true := by
  decide

private def t_Table2_c11_22 : NatCert :=
  (.leaf [0x3654302604145c623e04091b614f04491f6703040b63591104332d2903, 0x2c08560e0422185e4c04])

private theorem ok_Table2_c11_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e525092004049324489124b08 8 t_Table2_c11_22 = true := by
  decide

private def t_Table2_c11_23 : NatCert :=
  .branch 68 t_Table2_c11_21 t_Table2_c11_22

private theorem ok_Table2_c11_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e525092104049324489124b08 8 t_Table2_c11_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e520092000049324489124b08)
    (m2 := 0x8a520092000049320489124b08)
    (m3 := 0x8a520092000049320489124a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_21 ok_Table2_c11_22

private def t_Table2_c11_24 : NatCert :=
  .branch 56 t_Table2_c11_20 t_Table2_c11_23

private theorem ok_Table2_c11_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e525092104149324489124b08 8 t_Table2_c11_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e525092000009220489124b08)
    (m2 := 0x8a420092000009220089020b08)
    (m3 := 0x8a420092000009220089020b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_20 ok_Table2_c11_23

private def t_Table2_c11_25 : NatCert :=
  .branch 39 t_Table2_c11_19 t_Table2_c11_24

private theorem ok_Table2_c11_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509210414932c489124b08 8 t_Table2_c11_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e525092104141100481124b08)
    (m2 := 0x8e525012104141100481104100)
    (m3 := 0x84525012104141100481104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_19 ok_Table2_c11_24

private def t_Table2_c11_26 : NatCert :=
  .branch 32 t_Table2_c11_18 t_Table2_c11_25

private theorem ok_Table2_c11_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509210414932c589124b08 8 t_Table2_c11_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e525092104148228009020b08)
    (m2 := 0x8e524092000108228009020b08)
    (m3 := 0x8a424092000108228009020b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_18 ok_Table2_c11_25

private def t_Table2_c11_27 : NatCert :=
  .branch 21 t_Table2_c11_17 t_Table2_c11_26

private theorem ok_Table2_c11_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509210414932c589324b08 8 t_Table2_c11_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e525092104149324501004100)
    (m2 := 0x8e525090104141324501004100)
    (m3 := 0x6525010104141324501004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_17 ok_Table2_c11_26

private def t_Table2_c11_28 : NatCert :=
  .branch 15 t_Table2_c11_14 t_Table2_c11_27

private theorem ok_Table2_c11_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509210414932c58932cb08 8 t_Table2_c11_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e52509210414932c501100100)
    (m2 := 0x8e52509210414112c501100100)
    (m3 := 0xc52509010414112c501100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_14 ok_Table2_c11_27

private def t_Table2_c11_29 : NatCert :=
  .branch 74 t_Table2_c11_13 t_Table2_c11_28

private theorem ok_Table2_c11_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509610414932c58932cb08 8 t_Table2_c11_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e42008000004932c58932cb08)
    (m2 := 0x8e42008000004922808932cb08)
    (m3 := 0x8e420080000049228089328a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_13 ok_Table2_c11_28

private def t_Table2_c11_30 : NatCert :=
  .branch 57 t_Table2_c11_12 t_Table2_c11_29

private theorem ok_Table2_c11_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52509610434932c58932cb08 8 t_Table2_c11_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e52509410404110458932cb08)
    (m2 := 0x4525014104041104581104308)
    (m3 := 0x4525014104041104581104308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_12 ok_Table2_c11_29

private def t_Table2_c11_31 : NatCert :=
  .branch 80 t_Table2_c11_11 t_Table2_c11_30

private theorem ok_Table2_c11_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52519610434932c58932cb08 8 t_Table2_c11_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a42000200034932c58932cb08)
    (m2 := 0x8a42000200034922818932cb08)
    (m3 := 0x8a420002000349228189228a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_11 ok_Table2_c11_30

private def t_Table2_c11_32 : NatCert :=
  .branch 50 t_Table2_c11_8 t_Table2_c11_31

private theorem ok_Table2_c11_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e52519610434d32c58932cb08 8 t_Table2_c11_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e52519600020022808932cb08)
    (m2 := 0x8e421096000200228089228a08)
    (m3 := 0x8e421096000200228089228a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_8 ok_Table2_c11_31

private def t_Table2_c11_33 : NatCert :=
  .branch 90 t_Table2_c11_5 t_Table2_c11_32

private theorem ok_Table2_c11_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e56519610434d32c58932cb08 8 t_Table2_c11_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e00009210434d32c58932cb08)
    (m2 := 0x8e00009200030822858932cb08)
    (m3 := 0x8e00009200030822848822ca08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_5 ok_Table2_c11_32

private def t_Table2_c11_34 : NatCert :=
  .branch 26 t_Table2_c11_2 t_Table2_c11_33

private theorem ok_Table2_c11_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e56519610434d32c58d32cb08 8 t_Table2_c11_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8e56519610434d228480228a08)
    (m2 := 0x8e56519600020c228480228a08)
    (m3 := 0x8a46019600020c228480228a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c11_2 ok_Table2_c11_33

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_11`. -/
theorem Table2_104_chunk_11 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8e56519610434d32c58d32cb08 8 c = true :=
  ⟨t_Table2_c11_34, ok_Table2_c11_34⟩

private def t_Table2_c12_0 : NatCert :=
  (.leaf [0x0d1f654704312b255f0413070903045317510362014c4022030e1a02])

private theorem ok_Table2_c12_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24800a10810002082484886288 7 t_Table2_c12_0 = true := by
  decide

private def t_Table2_c12_1 : NatCert :=
  (.leaf [0x56014c5e1803405c3e0351015901])

private theorem ok_Table2_c12_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x524210014000000001000000 6 t_Table2_c12_1 = true := by
  decide

private def t_Table2_c12_2 : NatCert :=
  (.leaf [0x564a4044042c323008043e5c1462043654201a04592502505102, 0x185e4c2204])

private theorem ok_Table2_c12_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4525314114045102505100100 7 t_Table2_c12_2 = true := by
  decide

private def t_Table2_c12_3 : NatCert :=
  .branch 38 t_Table2_c12_1 t_Table2_c12_2

private theorem ok_Table2_c12_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4525314114045106505100100 7 t_Table2_c12_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4525314114000000001000100)
    (m2 := 0x4524210014000000001000000)
    (m3 := 0x524210014000000001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_1 ok_Table2_c12_2

private def t_Table2_c12_4 : NatCert :=
  (.leaf [0x312502591f2b47045f655317041307090304185e0236301a2004])

private theorem ok_Table2_c12_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20800800043082185880288 7 t_Table2_c12_4 = true := by
  decide

private def t_Table2_c12_5 : NatCert :=
  (.leaf [0x13072503311f2b47045965531704090351035f5e024c404a03223202])

private theorem ok_Table2_c12_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20a14810006082480880288 7 t_Table2_c12_5 = true := by
  decide

private def t_Table2_c12_6 : NatCert :=
  (.leaf [0x595317032b5f0725041f1365470409035103184002544a025e4c6203])

private theorem ok_Table2_c12_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24c21a14810000082081880288 7 t_Table2_c12_6 = true := by
  decide

private def t_Table2_c12_7 : NatCert :=
  (.leaf [0x2001562202542c2636044a403e44040e180814045c624c5e0453175103])

private theorem ok_Table2_c12_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4505a14114040104501904100 7 t_Table2_c12_7 = true := by
  decide

private def t_Table2_c12_8 : NatCert :=
  (.leaf [0x0717025f532b2504591365470409510303184c5e4004085602])

private theorem ok_Table2_c12_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c24a10810000082001880388 7 t_Table2_c12_8 = true := by
  decide

private def t_Table2_c12_9 : NatCert :=
  (.leaf [0x130725032b1f47035965175f040903510362015c4c224004140802])

private theorem ok_Table2_c12_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24920210810000082480980388 7 t_Table2_c12_9 = true := by
  decide

private def t_Table2_c12_10 : NatCert :=
  (.leaf [0x1f4702532b5f250459651317045e4c2240045c623e03510302])

private theorem ok_Table2_c12_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d20a10814000082480880008 7 t_Table2_c12_10 = true := by
  decide

private def t_Table2_c12_11 : NatCert :=
  (.leaf [0x13250703592b1f47045365175f0409035103140e02363002624402])

private theorem ok_Table2_c12_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24820a00900041082080984288 7 t_Table2_c12_11 = true := by
  decide

private def t_Table2_c12_12 : NatCert :=
  (.leaf [0x532b2503595f071704131f654704090351035e1802362630033e01])

private theorem ok_Table2_c12_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c20a00804041086081880288 7 t_Table2_c12_12 = true := by
  decide

private def t_Table2_c12_13 : NatCert :=
  (.leaf [0x5347651f04591707130414180e0336262c3004404a3e440409035103, 0x5f2b25034c625e5c04])

private theorem ok_Table2_c12_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d20a14914041186081984288 8 t_Table2_c12_13 = true := by
  decide

private def t_Table2_c12_14 : NatCert :=
  .branch 86 t_Table2_c12_12 t_Table2_c12_13

private theorem ok_Table2_c12_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d24a14914041186081984288 8 t_Table2_c12_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c20a00814041186081984288)
    (m2 := 0x20c20a00804041086081984288)
    (m3 := 0x20c20a00804041086081880288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_12 ok_Table2_c12_13

private def t_Table2_c12_15 : NatCert :=
  .branch 34 t_Table2_c12_11 t_Table2_c12_14

private theorem ok_Table2_c12_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d24a14914041186481984288 8 t_Table2_c12_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d24a14914041082080984288)
    (m2 := 0x24d20a00900041082080984288)
    (m3 := 0x24820a00900041082080984288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_11 ok_Table2_c12_14

private def t_Table2_c12_16 : NatCert :=
  .branch 8 t_Table2_c12_10 t_Table2_c12_15

private theorem ok_Table2_c12_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d24a14914041186481984388 8 t_Table2_c12_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d24a14914041186480880008)
    (m2 := 0x24d24a14914000082480880008)
    (m3 := 0x24d20a10814000082480880008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_10 ok_Table2_c12_15

private def t_Table2_c12_17 : NatCert :=
  .branch 84 t_Table2_c12_9 t_Table2_c12_16

private theorem ok_Table2_c12_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25a14914041186481984388 8 t_Table2_c12_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24920210814041186481984388)
    (m2 := 0x24920210810000082481984388)
    (m3 := 0x24920210810000082480980388) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_9 ok_Table2_c12_16

private def t_Table2_c12_18 : NatCert :=
  .branch 32 t_Table2_c12_8 t_Table2_c12_17

private theorem ok_Table2_c12_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25a14914041186581984388 8 t_Table2_c12_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25a14914040082001880388)
    (m2 := 0x24d24a10810000082001880388)
    (m3 := 0x20c24a10810000082001880388) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_8 ok_Table2_c12_17

private def t_Table2_c12_19 : NatCert :=
  .branch 49 t_Table2_c12_7 t_Table2_c12_18

private theorem ok_Table2_c12_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25a14914043186581984388 8 t_Table2_c12_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25a14914040104501984388)
    (m2 := 0x4505a14114040104501904100)
    (m3 := 0x4505a14114040104501904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_7 ok_Table2_c12_18

private def t_Table2_c12_20 : NatCert :=
  .branch 50 t_Table2_c12_6 t_Table2_c12_19

private theorem ok_Table2_c12_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25a14914047186581984388 8 t_Table2_c12_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25a14810000082081984388)
    (m2 := 0x24c21a14810000082081880288)
    (m3 := 0x24c21a14810000082081880288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_6 ok_Table2_c12_19

private def t_Table2_c12_21 : NatCert :=
  .branch 26 t_Table2_c12_5 t_Table2_c12_20

private theorem ok_Table2_c12_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25a14914047186585984388 8 t_Table2_c12_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25a14914047082480880288)
    (m2 := 0x24d25a14810006082480880288)
    (m3 := 0x20c20a14810006082480880288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_5 ok_Table2_c12_20

private def t_Table2_c12_22 : NatCert :=
  .branch 80 t_Table2_c12_4 t_Table2_c12_21

private theorem ok_Table2_c12_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25b14914047186585984388 8 t_Table2_c12_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20c20800800047186585984388)
    (m2 := 0x20c20800800043082185984388)
    (m3 := 0x20c20800800043082185880288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_4 ok_Table2_c12_21

private def t_Table2_c12_23 : NatCert :=
  .branch 13 t_Table2_c12_3 t_Table2_c12_22

private theorem ok_Table2_c12_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d25b14914047186585986388 8 t_Table2_c12_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d25b14914047186505100100)
    (m2 := 0x24d25b14914045106505100100)
    (m3 := 0x4525314114045106505100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_3 ok_Table2_c12_22

private def t_Table2_c12_24 : NatCert :=
  .branch 90 t_Table2_c12_0 t_Table2_c12_23

private theorem ok_Table2_c12_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d65b14914047186585986388 8 t_Table2_c12_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24800a10914047186585986388)
    (m2 := 0x24800a10810002082585986388)
    (m3 := 0x24800a10810002082484886288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c12_0 ok_Table2_c12_23

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_12`. -/
theorem Table2_104_chunk_12 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d65b14914047186585986388 8 c = true :=
  ⟨t_Table2_c12_24, ok_Table2_c12_24⟩

end ForbiddenDifferences
