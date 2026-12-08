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
# Branch-and-Bound Certificates for Table2 (Part 12)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c33_0 : NatCert :=
  (.leaf [0x30015a44021a203e5c046171025436187c04292d02775902])

private theorem ok_Table2_c33_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10820002161000104041220105000000 8 t_Table2_c33_0 = true := by
  decide

private def t_Table2_c33_1 : NatCert :=
  (.leaf [0x30015a44023701201a3e5c04716177035436187c04536902])

private theorem ok_Table2_c33_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x108202021418001040c1000105000000 8 t_Table2_c33_1 = true := by
  decide

private def t_Table2_c33_2 : NatCert :=
  (.leaf [0x3001545a361804201a3e5c044445024b2d027c7d022f0702])

private theorem ok_Table2_c33_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30000000141008304041a00105000080 8 t_Table2_c33_2 = true := by
  decide

private def t_Table2_c33_3 : NatCert :=
  (.leaf [0x5a3e5c03201a30034445024b612d0323076b033b830236187c03])

private theorem ok_Table2_c33_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x810000802140008304841200905000080 8 t_Table2_c33_3 = true := by
  decide

private def t_Table2_c33_4 : NatCert :=
  (.leaf [
    0x3b475983046f694b2d044544025a30021a203e5c045436187c04,
    0x6b232f29045f7d61370471770d0704])

private theorem ok_Table2_c33_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830828a02961008b048c1a20905002080 9 t_Table2_c33_4 = true := by
  decide

private def t_Table2_c33_5 : NatCert :=
  .branch 83 t_Table2_c33_3 t_Table2_c33_4

private theorem ok_Table2_c33_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830828a02961808b048c1a20905002080 9 t_Table2_c33_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830828a021400083048c1a20905002080)
    (m2 := 0x810000802140008304841200905002080)
    (m3 := 0x810000802140008304841200905000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_3 ok_Table2_c33_4

private def t_Table2_c33_6 : NatCert :=
  .branch 101 t_Table2_c33_2 t_Table2_c33_5

private theorem ok_Table2_c33_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830828a22961808b048c1a20905002080 9 t_Table2_c33_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830000000141008b048c1a20905002080)
    (m2 := 0x30000000141008304041a20905002080)
    (m3 := 0x30000000141008304041a00105000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_2 ok_Table2_c33_5

private def t_Table2_c33_7 : NatCert :=
  .branch 29 t_Table2_c33_1 t_Table2_c33_6

private theorem ok_Table2_c33_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830828a22961808b048c1a20925002080 9 t_Table2_c33_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830828a22961808b048c1000105000080)
    (m2 := 0x830828a229618001040c1000105000000)
    (m3 := 0x8308202021418001040c1000105000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_1 ok_Table2_c33_6

private def t_Table2_c33_8 : NatCert :=
  .branch 65 t_Table2_c33_0 t_Table2_c33_7

private theorem ok_Table2_c33_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830828a22961808b248c1a20925002080 9 t_Table2_c33_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830828a22961000104041220925002080)
    (m2 := 0x830820002161000104041220105000080)
    (m3 := 0x10820002161000104041220105000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_0 ok_Table2_c33_7

private def t_Table2_c33_9 : NatCert :=
  (.leaf [
    0x1d230d07043b7d5983044b734561042d2c02224c405e045638801a04,
    0x415f6f690465476b3704712f532904])

private theorem ok_Table2_c33_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200a8a22c24818a30980b20c24002080 9 t_Table2_c33_9 = true := by
  decide

private def t_Table2_c33_10 : NatCert :=
  (.leaf [0x5c014c76026173025e7c180371290280624403775902])

private theorem ok_Table2_c33_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110ca0006520010100000020001000000 8 t_Table2_c33_10 = true := by
  decide

private def t_Table2_c33_11 : NatCert :=
  (.leaf [0x625c024b014544024c5e4018042f7d02807c7603730702])

private theorem ok_Table2_c33_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130480004500018310000800001000080 8 t_Table2_c33_11 = true := by
  decide

private def t_Table2_c33_12 : NatCert :=
  (.leaf [0x4b2f025c014c76028062440345294703777302407c1803])

private theorem ok_Table2_c33_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110c80004100018b10000820001000000 8 t_Table2_c33_12 = true := by
  decide

private def t_Table2_c33_13 : NatCert :=
  (.leaf [0x5c01613702454b6903476f5329046244024c405e18047c8076037d8302])

private theorem ok_Table2_c33_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930408206500818b10080020001000000 8 t_Table2_c33_13 = true := by
  decide

private def t_Table2_c33_14 : NatCert :=
  (.leaf [
    0x2f234b6904773b5983047d73376104625c024544024c5e401804807c7603,
    0x471d6f6b04710d532904])

private theorem ok_Table2_c33_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8a06520818b10880820821002000 9 t_Table2_c33_14 = true := by
  decide

private def t_Table2_c33_15 : NatCert :=
  .branch 7 t_Table2_c33_13 t_Table2_c33_14

private theorem ok_Table2_c33_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8a06520818b10880820821002080 9 t_Table2_c33_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930ca8a06520818b10880820821000000)
    (m2 := 0x930ca8a06520818b10080020001000000)
    (m3 := 0x930ca8a06500818b10080020001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_13 ok_Table2_c33_14

private def t_Table2_c33_16 : NatCert :=
  .branch 95 t_Table2_c33_12 t_Table2_c33_15

private theorem ok_Table2_c33_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8a06d20818b10880820821002080 9 t_Table2_c33_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930c80004100018b10880820821002080)
    (m2 := 0x110c80004100018b10000820821002080)
    (m3 := 0x110c80004100018b10000820001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_12 ok_Table2_c33_15

private def t_Table2_c33_17 : NatCert :=
  .branch 101 t_Table2_c33_11 t_Table2_c33_16

private theorem ok_Table2_c33_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8a26d20818b10880820821002080 9 t_Table2_c33_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930480004500018b10880820821002080)
    (m2 := 0x130480004500018310000820821002080)
    (m3 := 0x130480004500018310000800001000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_11 ok_Table2_c33_16

private def t_Table2_c33_18 : NatCert :=
  .branch 65 t_Table2_c33_10 t_Table2_c33_17

private theorem ok_Table2_c33_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8a26d20818b30880820821002080 9 t_Table2_c33_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930ca8a26d20010100000020821002080)
    (m2 := 0x930ca0006520010100000020001000080)
    (m3 := 0x110ca0006520010100000020001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_10 ok_Table2_c33_17

private def t_Table2_c33_19 : NatCert :=
  (.leaf [0x4c5e1803225026037a3280035a59027729022d6102])

private theorem ok_Table2_c33_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104800002460110000004224401000000 8 t_Table2_c33_19 = true := by
  decide

private def t_Table2_c33_20 : NatCert :=
  (.leaf [
    0x2f6b23070459777d83042d376103225e40180432505a26044c7a8003,
    0x3b1d5f65046f454b69040d47532904])

private theorem ok_Table2_c33_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x924808a22c60918a10884a24c21002080 9 t_Table2_c33_20 = true := by
  decide

private def t_Table2_c33_21 : NatCert :=
  .branch 65 t_Table2_c33_19 t_Table2_c33_20

private theorem ok_Table2_c33_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x924808a22c60918a30884a24c21002080 9 t_Table2_c33_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x924808a22c60110000004224c21002080)
    (m2 := 0x924800002460110000004224401000080)
    (m3 := 0x104800002460110000004224401000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_19 ok_Table2_c33_20

private def t_Table2_c33_22 : NatCert :=
  (.leaf [0x71650d53047d77598304372d024c40185e045008027c76027a563803, 0x5f23076b04])

private theorem ok_Table2_c33_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834c20820c24910010180200801002180 8 t_Table2_c33_22 = true := by
  decide

private def t_Table2_c33_23 : NatCert :=
  (.leaf [0x4c185e03617371037c76022d29025008027a563803775902])

private theorem ok_Table2_c33_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14ca0002424110000100220001000100 8 t_Table2_c33_23 = true := by
  decide

private def t_Table2_c33_24 : NatCert :=
  (.leaf [0x4c4050034b2d2f037c76027773021808022947027a563803])

private theorem ok_Table2_c33_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14c80000004118810100a20001000100 8 t_Table2_c33_24 = true := by
  decide

private def t_Table2_c33_25 : NatCert :=
  (.leaf [0x4c40185e044b692d031d3b59035008027c76027a563803])

private theorem ok_Table2_c33_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14400200424118010900200021000100 8 t_Table2_c33_25 = true := by
  decide

private def t_Table2_c33_26 : NatCert :=
  (.leaf [0x50014c40185e040807024b732d032f7d027c76027a563803])

private theorem ok_Table2_c33_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x34480000404118010100a00001000180 8 t_Table2_c33_26 = true := by
  decide

private def t_Table2_c33_27 : NatCert :=
  (.leaf [
    0x3b777d8304734b2d61044c40185e04565008037c7a7603373802,
    0x1d0d472904236b2f0704596f695304])

private theorem ok_Table2_c33_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834c88a02424918810980a20821002180 9 t_Table2_c33_27 = true := by
  decide

private def t_Table2_c33_28 : NatCert :=
  .branch 101 t_Table2_c33_26 t_Table2_c33_27

private theorem ok_Table2_c33_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834c88a22424918810980a20821002180 9 t_Table2_c33_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x834480000404118810980a20821002180)
    (m2 := 0x34480000404118010100a20821002180)
    (m3 := 0x34480000404118010100a00001000180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_26 ok_Table2_c33_27

private def t_Table2_c33_29 : NatCert :=
  .branch 113 t_Table2_c33_25 t_Table2_c33_28

private theorem ok_Table2_c33_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834ca8a22424918810980a20821002180 9 t_Table2_c33_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x14400200424918810980a20821002180)
    (m2 := 0x14400200424118010980a20821002180)
    (m3 := 0x14400200424118010900200021002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_25 ok_Table2_c33_28

private def t_Table2_c33_30 : NatCert :=
  .branch 95 t_Table2_c33_24 t_Table2_c33_29

private theorem ok_Table2_c33_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834ca8a22c24918810980a20821002180 9 t_Table2_c33_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x834c80000004118810980a20821002180)
    (m2 := 0x14c80000004118810100a20821002180)
    (m3 := 0x14c80000004118810100a20001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_24 ok_Table2_c33_29

private def t_Table2_c33_31 : NatCert :=
  .branch 65 t_Table2_c33_23 t_Table2_c33_30

private theorem ok_Table2_c33_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834ca8a22c24918830980a20821002180 9 t_Table2_c33_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x834ca8a22c24110000100220821002180)
    (m2 := 0x834ca0002424110000100220001000180)
    (m3 := 0x14ca0002424110000100220001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_23 ok_Table2_c33_30

private def t_Table2_c33_32 : NatCert :=
  .branch 69 t_Table2_c33_22 t_Table2_c33_31

private theorem ok_Table2_c33_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834ca8a22c24918a30980a20821002180 9 t_Table2_c33_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x834ca8a22c24910010180a20821002180)
    (m2 := 0x834c20820c24910010180200801002180)
    (m3 := 0x834c20820c24910010180200801002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_22 ok_Table2_c33_31

private def t_Table2_c33_33 : NatCert :=
  (.leaf [0x2f30024b732d0377760245294703367c1803266e023e01])

private theorem ok_Table2_c33_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10c84000000008a04041a24001000000 8 t_Table2_c33_33 = true := by
  decide

private def t_Table2_c33_34 : NatCert :=
  (.leaf [0x29012f3002767702732d02367c1803454b47038038021a6802])

private theorem ok_Table2_c33_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110c80100000008a00141a20005000000 8 t_Table2_c33_34 = true := by
  decide

private def t_Table2_c33_35 : NatCert :=
  (.leaf [0x4c4022032f77024b732d034a5a02326e0245294703767c02])

private theorem ok_Table2_c33_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10c8400004001ca10004a20400000000 8 t_Table2_c33_35 = true := by
  decide

private def t_Table2_c33_36 : NatCert :=
  (.leaf [
    0x26686e620436540e18047a807c76042f77024b732d0345294703,
    0x4a443e38045c4c402204325a083004])

private theorem ok_Table2_c33_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c8410414101cb14145a24401004100 9 t_Table2_c33_36 = true := by
  decide

private def t_Table2_c33_37 : NatCert :=
  .branch 26 t_Table2_c33_35 t_Table2_c33_36

private theorem ok_Table2_c33_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c8410414101cb14145a24405004100 9 t_Table2_c33_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c8410414101cb14145a20400000000)
    (m2 := 0x114c8410414101ca10004a20400000000)
    (m3 := 0x114c8400004001ca10004a20400000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_35 ok_Table2_c33_36

private def t_Table2_c33_38 : NatCert :=
  .branch 80 t_Table2_c33_34 t_Table2_c33_37

private theorem ok_Table2_c33_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c8410414111cb14145a24405004100 9 t_Table2_c33_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c84100000008a00145a24405004100)
    (m2 := 0x110c80100000008a00141a20005004100)
    (m3 := 0x110c80100000008a00141a20005000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_34 ok_Table2_c33_37

private def t_Table2_c33_39 : NatCert :=
  .branch 86 t_Table2_c33_33 t_Table2_c33_38

private theorem ok_Table2_c33_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c8410414511cb14145a24405004100 9 t_Table2_c33_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114c84000000008a14145a24405004100)
    (m2 := 0x10c84000000008a04041a24005004100)
    (m3 := 0x10c84000000008a04041a24001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_33 ok_Table2_c33_38

private def t_Table2_c33_40 : NatCert :=
  (.leaf [0x30015436180361737103260844037c7602292d02775902])

private theorem ok_Table2_c33_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10ca0002021000100041224001000100 8 t_Table2_c33_40 = true := by
  decide

private def t_Table2_c33_41 : NatCert :=
  (.leaf [0x7c017630024c5e7a22046173710336180e03292d02775902])

private theorem ok_Table2_c33_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14ca0002420010000041220401004000 8 t_Table2_c33_41 = true := by
  decide

private def t_Table2_c33_42 : NatCert :=
  (.leaf [
    0x56502232044c365e30047a80767c047761737104292d025a5902,
    0x181a080e04544a383e042662686e04])

private theorem ok_Table2_c33_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114ca4106465114004145224405004100 9 t_Table2_c33_42 = true := by
  decide

private def t_Table2_c33_43 : NatCert :=
  .branch 68 t_Table2_c33_41 t_Table2_c33_42

private theorem ok_Table2_c33_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114ca4106465114104145224405004100 9 t_Table2_c33_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114ca4106460010000041224405004100)
    (m2 := 0x114ca0002420010000041220401004100)
    (m3 := 0x14ca0002420010000041220401004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_41 ok_Table2_c33_42

private def t_Table2_c33_44 : NatCert :=
  .branch 92 t_Table2_c33_40 t_Table2_c33_43

private theorem ok_Table2_c33_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114ca4106565114104145224405004100 9 t_Table2_c33_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114ca0002021000104145224405004100)
    (m2 := 0x10ca0002021000100041224405004100)
    (m3 := 0x10ca0002021000100041224001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_40 ok_Table2_c33_43

private def t_Table2_c33_45 : NatCert :=
  (.leaf [0x6f69450371230d07043b7d598304734b2d61045444260336081803, 0x1d2f6b29046547533704])

private theorem ok_Table2_c33_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200a8a22021808b008c0a24821002180 8 t_Table2_c33_45 = true := by
  decide

private def t_Table2_c33_46 : NatCert :=
  (.leaf [
    0x3b6f6945041d47238304734b612d042f30020826440336547c1804,
    0x716529037d530d37046b77590704])

private theorem ok_Table2_c33_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8308a8a22021808b008c1a24821002180 9 t_Table2_c33_46 = true := by
  decide

private def t_Table2_c33_47 : NatCert :=
  .branch 118 t_Table2_c33_45 t_Table2_c33_46

private theorem ok_Table2_c33_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830ca8a22021808b008c1a24821002180 9 t_Table2_c33_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200a8a22021808b008c1a24821002180)
    (m2 := 0x8200a8a22021808b008c1a24821002180)
    (m3 := 0x8200a8a22021808b008c0a24821002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_45 ok_Table2_c33_46

private def t_Table2_c33_48 : NatCert :=
  (.leaf [0x3001365e180361732d03236b02266e027c76027153023e01])

private theorem ok_Table2_c33_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104a4802400800004041204801000000 8 t_Table2_c33_48 = true := by
  decide

private def t_Table2_c33_49 : NatCert :=
  (.leaf [0x2654021a3880620432080e0361732d03236b027153025a7602])

private theorem ok_Table2_c33_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1004a0806041800000104204804004100 8 t_Table2_c33_49 = true := by
  decide

private def t_Table2_c33_50 : NatCert :=
  (.leaf [
    0x683e446204504a6e0e047a807c760461732d0371236b03545302,
    0x26361a380408325a30045e184c2204])

private theorem ok_Table2_c33_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144a4906441914104145204c05004100 9 t_Table2_c33_50 = true := by
  decide

private def t_Table2_c33_51 : NatCert :=
  .branch 64 t_Table2_c33_49 t_Table2_c33_50

private theorem ok_Table2_c33_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144a4906441914114145204c05004100 9 t_Table2_c33_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1144a4906441800000104204c05004100)
    (m2 := 0x1144a0806041800000104204804004100)
    (m3 := 0x1004a0806041800000104204804004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_49 ok_Table2_c33_50

private def t_Table2_c33_52 : NatCert :=
  .branch 86 t_Table2_c33_48 t_Table2_c33_51

private theorem ok_Table2_c33_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1144a4906445914114145204c05004100 9 t_Table2_c33_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1144a4802400800014145204c05004100)
    (m2 := 0x104a4802400800004041204805004100)
    (m3 := 0x104a4802400800004041204801000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_48 ok_Table2_c33_51

private def t_Table2_c33_53 : NatCert :=
  (.leaf [0x300118012d01694b4503361a38037c8076035e68021d5902])

private theorem ok_Table2_c33_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110400300420008200141200025000000 8 t_Table2_c33_53 = true := by
  decide

private def t_Table2_c33_54 : NatCert :=
  (.leaf [0x650d53037d8302367c180377596b07043076021a8038035e6802474502])

private theorem ok_Table2_c33_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930c00920420800a00141000005002080 8 t_Table2_c33_54 = true := by
  decide

private def t_Table2_c33_55 : NatCert :=
  (.leaf [
    0x734b614504654723830477592f07045e367c18041a803803307602696802,
    0x1d6b296f047d0d375304])

private theorem ok_Table2_c33_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930c88b22420808a001c1820825002080 9 t_Table2_c33_55 = true := by
  decide

private def t_Table2_c33_56 : NatCert :=
  .branch 45 t_Table2_c33_54 t_Table2_c33_55

private theorem ok_Table2_c33_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930c88b22420808a001c1a20825002080 9 t_Table2_c33_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930c88b22420808a00141000005002080)
    (m2 := 0x930c88b20420800a00141000005002080)
    (m3 := 0x930c00920420800a00141000005002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_54 ok_Table2_c33_55

private def t_Table2_c33_57 : NatCert :=
  .branch 113 t_Table2_c33_53 t_Table2_c33_56

private theorem ok_Table2_c33_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930ca8b22420808a001c1a20825002080 9 t_Table2_c33_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110400300420808a001c1a20825002080)
    (m2 := 0x1104003004200082001c1a20825002080)
    (m3 := 0x110400300420008200141200025002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_53 ok_Table2_c33_56

private def t_Table2_c33_58 : NatCert :=
  (.leaf [0x32383e22043608180e04685e6e62047a807c76044445024b2d02, 0x4a404c56041a54263004])

private theorem ok_Table2_c33_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440410440501c314145204405004100 8 t_Table2_c33_58 = true := by
  decide

private def t_Table2_c33_59 : NatCert :=
  (.leaf [
    0x1a08180e0468266e6204365a5e30047a807c76046945024b2d1d03,
    0x404c0256444a540432383e2204])

private theorem ok_Table2_c33_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440430444501c314145204425004100 9 t_Table2_c33_59 = true := by
  decide

private def t_Table2_c33_60 : NatCert :=
  .branch 89 t_Table2_c33_58 t_Table2_c33_59

private theorem ok_Table2_c33_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440430446501c314145204425004100 9 t_Table2_c33_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11440410440501c314145204425004100)
    (m2 := 0x11440410440501c314145204425004100)
    (m3 := 0x11440410440501c314145204405004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_58 ok_Table2_c33_59

private def t_Table2_c33_61 : NatCert :=
  (.leaf [
    0x470d2953046f694b45047361372d04772f6b07047d7c021d23658304,
    0x4c684022041a388062047a6e0e03])

private theorem ok_Table2_c33_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93488cb26000818a10180a20c24006080 9 t_Table2_c33_61 = true := by
  decide

private def t_Table2_c33_62 : NatCert :=
  (.leaf [0x5e01404c224a047d012d014b2f45037307027c76026e3202])

private theorem ok_Table2_c33_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3048400040001c210004a00400000080 8 t_Table2_c33_62 = true := by
  decide

private def t_Table2_c33_63 : NatCert :=
  (.leaf [0x4b6f6945042f236b07041d597d83047c5e0240224c4a047776026e3202, 0x47290d530473612d3704])

private theorem ok_Table2_c33_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c8ca0242081ca10084a20c20002080 9 t_Table2_c33_63 = true := by
  decide

private def t_Table2_c33_64 : NatCert :=
  .branch 101 t_Table2_c33_62 t_Table2_c33_63

private theorem ok_Table2_c33_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c8ca2242081ca10084a20c20002080 9 t_Table2_c33_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x83048400040001ca10084a20c20002080)
    (m2 := 0x3048400040001c210004a20c20002080)
    (m3 := 0x3048400040001c210004a00400000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_62 ok_Table2_c33_63

private def t_Table2_c33_65 : NatCert :=
  (.leaf [
    0x47530d29044b456103405e7c18041d596b070477737d83044c307603,
    0x6e0868036f6502232d2f6904])

private theorem ok_Table2_c33_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c8cb22420818a10001a20821002180 9 t_Table2_c33_65 = true := by
  decide

private def t_Table2_c33_66 : NatCert :=
  (.leaf [
    0x7377617d046e0e32032f692d03445662034c225e18040807027a7c807604,
    0x3654263004403e684a04])

private theorem ok_Table2_c33_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134c84306405014114045a04401004180 9 t_Table2_c33_66 = true := by
  decide

private def t_Table2_c33_67 : NatCert :=
  (.leaf [0x443e6280042630023236080e045e54187c0476770273613703536902, 0x40687a6e044c564a2204])

private theorem ok_Table2_c33_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c843064058141140c5004401004100 9 t_Table2_c33_67 = true := by
  decide

private def t_Table2_c33_68 : NatCert :=
  (.leaf [0x44323e030d0e02547c0261372d032f236b0704736f694504777d598304, 0x652953036e082603])

private theorem ok_Table2_c33_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x83088ca22021800304084a24800006180 9 t_Table2_c33_68 = true := by
  decide

private def t_Table2_c33_69 : NatCert :=
  (.leaf [0x730d0703232d694b04767c02777d59830436180e035e7a2203302f02, 0x6b61370365536f2904])

private theorem ok_Table2_c33_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x834c88a224208080000c1a20c01006080 9 t_Table2_c33_69 = true := by
  decide

private def t_Table2_c33_70 : NatCert :=
  (.leaf [0x3e017361372d04367c5e18042f236b0704696f4b450477597d8304307602, 0x65290d53046e2602])

private theorem ok_Table2_c33_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830c8ca224208082040c1a24801002080 9 t_Table2_c33_70 = true := by
  decide

private def t_Table2_c33_71 : NatCert :=
  (.leaf [
    0x36540e18042f6b2307046e685e6204696f4b4504777d5983047a7c807604,
    0x65530d29043e404a220473612d37040826323004])

private theorem ok_Table2_c33_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642180c2140c5a24c01006180 10 t_Table2_c33_71 = true := by
  decide

private def t_Table2_c33_72 : NatCert :=
  .branch 86 t_Table2_c33_70 t_Table2_c33_71

private theorem ok_Table2_c33_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642580c2140c5a24c01006180 10 t_Table2_c33_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8ca224208082140c5a24c01006180)
    (m2 := 0x830c8ca224208082040c1a24801006180)
    (m3 := 0x830c8ca224208082040c1a24801002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_70 ok_Table2_c33_71

private def t_Table2_c33_73 : NatCert :=
  .branch 68 t_Table2_c33_69 t_Table2_c33_72

private theorem ok_Table2_c33_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642580c3140c5a24c01006180 10 t_Table2_c33_73 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb264208080000c1a24c01006180)
    (m2 := 0x934c88a224208080000c1a20c01006180)
    (m3 := 0x834c88a224208080000c1a20c01006080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_69 ok_Table2_c33_72

private def t_Table2_c33_74 : NatCert :=
  .branch 76 t_Table2_c33_68 t_Table2_c33_73

private theorem ok_Table2_c33_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642581c3140c5a24c01006180 10 t_Table2_c33_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb260218003040c5a24c01006180)
    (m2 := 0x83088ca22021800304084a24800006180)
    (m3 := 0x83088ca22021800304084a24800006180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_68 ok_Table2_c33_73

private def t_Table2_c33_75 : NatCert :=
  .branch 29 t_Table2_c33_67 t_Table2_c33_74

private theorem ok_Table2_c33_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642581c3140c5a24c21006180 10 t_Table2_c33_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb2642581c3140c5004401004180)
    (m2 := 0x934c8cb264258141140c5004401004100)
    (m3 := 0x934c843064058141140c5004401004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_67 ok_Table2_c33_74

private def t_Table2_c33_76 : NatCert :=
  .branch 71 t_Table2_c33_66 t_Table2_c33_75

private theorem ok_Table2_c33_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642581cb140c5a24c21006180 10 t_Table2_c33_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb26405014114045a24c21006180)
    (m2 := 0x934c84306405014114045a04401006180)
    (m3 := 0x134c84306405014114045a04401004180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_66 ok_Table2_c33_75

private def t_Table2_c33_77 : NatCert :=
  .branch 56 t_Table2_c33_65 t_Table2_c33_76

private theorem ok_Table2_c33_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642581cb141c5a24c21006180 10 t_Table2_c33_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb26425818a10001a20c21006180)
    (m2 := 0x934c8cb22420818a10001a20821002180)
    (m3 := 0x830c8cb22420818a10001a20821002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_65 ok_Table2_c33_76

private def t_Table2_c33_78 : NatCert :=
  .branch 26 t_Table2_c33_64 t_Table2_c33_77

private theorem ok_Table2_c33_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2642581cb141c5a24c25006180 10 t_Table2_c33_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb2642581cb141c5a20c20002080)
    (m2 := 0x934c8cb2642581ca10084a20c20002080)
    (m3 := 0x934c8ca2242081ca10084a20c20002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_64 ok_Table2_c33_77

private def t_Table2_c33_79 : NatCert :=
  .branch 90 t_Table2_c33_61 t_Table2_c33_78

private theorem ok_Table2_c33_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c8cb2646581cb141c5a24c25006180 10 t_Table2_c33_79 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8cb26000818b141c5a24c25006180)
    (m2 := 0x93488cb26000818a10180a20c25006180)
    (m3 := 0x93488cb26000818a10180a20c24006080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_61 ok_Table2_c33_78

private def t_Table2_c33_80 : NatCert :=
  .branch 113 t_Table2_c33_60 t_Table2_c33_79

private theorem ok_Table2_c33_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb2646581cb141c5a24c25006180 10 t_Table2_c33_80 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11440430446581cb141c5a24c25006180)
    (m2 := 0x11440430446501c3141c5a24c25006180)
    (m3 := 0x11440430446501c314145204425006180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_60 ok_Table2_c33_79

private def t_Table2_c33_81 : NatCert :=
  .branch 80 t_Table2_c33_57 t_Table2_c33_80

private theorem ok_Table2_c33_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb2646591cb141c5a24c25006180 10 t_Table2_c33_81 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934cacb22420808a001c5a24c25006180)
    (m2 := 0x930ca8b22420808a001c1a20825006180)
    (m3 := 0x930ca8b22420808a001c1a20825002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_57 ok_Table2_c33_80

private def t_Table2_c33_82 : NatCert :=
  .branch 59 t_Table2_c33_52 t_Table2_c33_81

private theorem ok_Table2_c33_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb2646591cb149c5a24c25006180 10 t_Table2_c33_82 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934cacb26465914114145204c25006180)
    (m2 := 0x934ca4906445914114145204c05004100)
    (m3 := 0x1144a4906445914114145204c05004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_52 ok_Table2_c33_81

private def t_Table2_c33_83 : NatCert :=
  .branch 92 t_Table2_c33_47 t_Table2_c33_82

private theorem ok_Table2_c33_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb2656591cb149c5a24c25006180 10 t_Table2_c33_83 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934ca8a22021808b149c5a24c25006180)
    (m2 := 0x830ca8a22021808b008c1a24c25006180)
    (m3 := 0x830ca8a22021808b008c1a24821002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_47 ok_Table2_c33_82

private def t_Table2_c33_84 : NatCert :=
  .branch 65 t_Table2_c33_44 t_Table2_c33_83

private theorem ok_Table2_c33_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb2656591cb349c5a24c25006180 10 t_Table2_c33_84 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934cacb26565114104145224c25006180)
    (m2 := 0x934ca4106565114104145224405004180)
    (m3 := 0x114ca4106565114104145224405004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_44 ok_Table2_c33_83

private def t_Table2_c33_85 : NatCert :=
  .branch 95 t_Table2_c33_39 t_Table2_c33_84

private theorem ok_Table2_c33_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb26d6591cb349c5a24c25006180 10 t_Table2_c33_85 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934c8410414511cb349c5a24c25006180)
    (m2 := 0x114c8410414511cb14145a24c25006180)
    (m3 := 0x114c8410414511cb14145a24405004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_39 ok_Table2_c33_84

private def t_Table2_c33_86 : NatCert :=
  .branch 32 t_Table2_c33_32 t_Table2_c33_85

private theorem ok_Table2_c33_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cacb26d6591cb349c5a24d25006180 10 t_Table2_c33_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934cacb26d6591cb349c0a20821002180)
    (m2 := 0x934cacb26d64918a30980a20821002180)
    (m3 := 0x934ca8a22c24918a30980a20821002180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_32 ok_Table2_c33_85

private def t_Table2_c33_87 : NatCert :=
  .branch 114 t_Table2_c33_21 t_Table2_c33_86

private theorem ok_Table2_c33_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cecb26d6591cb349c5a24d25006180 10 t_Table2_c33_87 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x924808a22d6591cb349c5a24d25006180)
    (m2 := 0x924808a22c60918a309c5a24d25006180)
    (m3 := 0x924808a22c60918a30884a24c21006180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_21 ok_Table2_c33_86

private def t_Table2_c33_88 : NatCert :=
  .branch 44 t_Table2_c33_18 t_Table2_c33_87

private theorem ok_Table2_c33_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934cecb26d6591cb349c5b24d25006180 10 t_Table2_c33_88 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x934cecb26d6591cb30880820821006180)
    (m2 := 0x934cecb26d20818b30880820821002080)
    (m3 := 0x930ca8a26d20818b30880820821002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_18 ok_Table2_c33_87

private def t_Table2_c33_89 : NatCert :=
  .branch 120 t_Table2_c33_9 t_Table2_c33_88

private theorem ok_Table2_c33_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935cecb26d6591cb349c5b24d25006180 10 t_Table2_c33_89 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200a8a26d6591cb349c5b24d25006180)
    (m2 := 0x9200a8a22c24818a349c5b24d25006180)
    (m3 := 0x9200a8a22c24818a30980b20c25006180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_9 ok_Table2_c33_88

private def t_Table2_c33_90 : NatCert :=
  .branch 116 t_Table2_c33_8 t_Table2_c33_89

private theorem ok_Table2_c33_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935decb26d6591cb349c5b24d25006180 10 t_Table2_c33_90 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830828a22d6591cb349c5b24d25006180)
    (m2 := 0x830828a22961808b249c5b24d25006180)
    (m3 := 0x830828a22961808b248c1a20925006180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c33_8 ok_Table2_c33_89

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_33`. -/
theorem Table2_132_chunk_33 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x935decb26d6591cb349c5b24d25006180 10 c = true :=
  ⟨t_Table2_c33_90, ok_Table2_c33_90⟩

end ForbiddenDifferences
