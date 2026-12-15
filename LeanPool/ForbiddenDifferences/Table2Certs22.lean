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
# Branch-and-Bound Certificates for Table2 (Part 22)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c48_0 : NatCert :=
  (.leaf [0x6d434f31040f090305047f80025d537b03224c5e400456381a2c04, 0x61017371496704])

private theorem ok_Table2_c48_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1880a2082604892090102100404008228 9 t_Table2_c48_0 = true := by
  decide

private def t_Table2_c48_1 : NatCert :=
  (.leaf [0x734f49036d090331040f797b7f0471055303747602302c027a5c02, 0x5d616703])

private theorem ok_Table2_c48_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8e5a2082300882000003100000008228 8 t_Table2_c48_1 = true := by
  decide

private def t_Table2_c48_2 : NatCert :=
  (.leaf [0x6d79317f045e4c30360474222c0371055303767c027a0e5c1404, 0x5d7b027309614f040f67034904])

private theorem ok_Table2_c48_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9e5a208270089200004310040010c228 9 t_Table2_c48_2 = true := by
  decide

private def t_Table2_c48_3 : NatCert :=
  .branch 24 t_Table2_c48_1 t_Table2_c48_2

private theorem ok_Table2_c48_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9e5a208270089200004310040110c228 9 t_Table2_c48_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9e5a2082700892000043100000008228)
    (m2 := 0x9e5a2082700882000003100000008228)
    (m3 := 0x9e5a2082300882000003100000008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_1 ok_Table2_c48_2

private def t_Table2_c48_4 : NatCert :=
  (.leaf [0x6d496703043008262c040f797f7b047153050336547c1804747602, 0x73310243094f6104])

private theorem ok_Table2_c48_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a5a2082001882080043104001008328 9 t_Table2_c48_4 = true := by
  decide

private def t_Table2_c48_5 : NatCert :=
  (.leaf [0x4353494f04797b7f030f090305041a300236187c0354205a3e04, 0x710131016d67615d04])

private theorem ok_Table2_c48_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a022082241882084043000105008228 9 t_Table2_c48_5 = true := by
  decide

private def t_Table2_c48_6 : NatCert :=
  (.leaf [0x490f67030454724a036d43317f045d5305035a3608180426206203, 0x710130017361094f04])

private theorem ok_Table2_c48_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800e2086241886080043004101008328 9 t_Table2_c48_6 = true := by
  decide

private def t_Table2_c48_7 : NatCert :=
  (.leaf [0x43494f036d090331040f797f7b04715305037c5e184004621402804c7603, 0x7361675d04])

private theorem ok_Table2_c48_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2086600892090002000001108228 9 t_Table2_c48_7 = true := by
  decide

private def t_Table2_c48_8 : NatCert :=
  (.leaf [0x6d090331040f797f7b04715305034c40185e045008027c7602563802, 0x735d676104434f4903])

private theorem ok_Table2_c48_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a2082604992090102000001008328 9 t_Table2_c48_8 = true := by
  decide

private def t_Table2_c48_9 : NatCert :=
  (.leaf [0x22016d43674904184c5e4004505a26030f090305045d537b0332148003, 0x4f7931037f6102])

private theorem ok_Table2_c48_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a002082640992090006004401108228 9 t_Table2_c48_9 = true := by
  decide

private def t_Table2_c48_10 : NatCert :=
  (.leaf [0x266e025e367c180473490367044309314f040f797f7b0471530503307602, 0x6d5d61033e01])

private theorem ok_Table2_c48_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a6082600882084043004001008228 9 t_Table2_c48_10 = true := by
  decide

private def t_Table2_c48_11 : NatCert :=
  (.leaf [0x73090331040f797f7b04715305037c3618031a8038035e6802307602, 0x5d61026d67434904])

private theorem ok_Table2_c48_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2182600802080143000005008228 9 t_Table2_c48_11 = true := by
  decide

private def t_Table2_c48_12 : NatCert :=
  (.leaf [0x4349534f04797b7f035e4c4018040f09030504544a0268621a037c7602, 0x6d5d027367617104])

private theorem ok_Table2_c48_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a2186601896090000000005008228 9 t_Table2_c48_12 = true := by
  decide

private def t_Table2_c48_13 : NatCert :=
  (.leaf [0x73090331040f797f7b04715305034c22024a6e025e407c03765a02, 0x5d6167036d43494f04])

private theorem ok_Table2_c48_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a6082640896090002000400008228 9 t_Table2_c48_13 = true := by
  decide

private def t_Table2_c48_14 : NatCert :=
  (.leaf [0x6d736703040f797f7b04715305033130021462025e1836037c807603, 0x5d016143094f04])

private theorem ok_Table2_c48_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2086600880080043000001108228 9 t_Table2_c48_14 = true := by
  decide

private def t_Table2_c48_15 : NatCert :=
  (.leaf [0x36542638045e4c4022043e6268031814080e047c8076030f7b02530502, 0x305a02])

private theorem ok_Table2_c48_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11840010444181001414100440110c120 9 t_Table2_c48_15 = true := by
  decide

private def t_Table2_c48_16 : NatCert :=
  (.leaf [0x43494f037309033104797f7b03715305030f0e02383e0214082603807602, 0x676102])

private theorem ok_Table2_c48_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a4a008200088208410200400010c328 9 t_Table2_c48_16 = true := by
  decide

private def t_Table2_c48_17 : NatCert :=
  (.leaf [0x2614386204080e6e033e406822044c8076037c7b024301530502, 0x180136545a3004])

private theorem ok_Table2_c48_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x118404104041810094141004401104120 9 t_Table2_c48_17 = true := by
  decide

private def t_Table2_c48_18 : NatCert :=
  (.leaf [0x675d61037c7b0208266e0343537149044f7931030f09030504304c7603, 0x7f01360e1803])

private theorem ok_Table2_c48_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a42408220089208004300400100c328 9 t_Table2_c48_18 = true := by
  decide

private def t_Table2_c48_19 : NatCert :=
  (.leaf [
    0x18404c22042662686e0443677149044f7931030f09030504807c7603,
    0x08305a1404380e3654047f6102535d7b03])

private theorem ok_Table2_c48_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a42418624189209014300440110c328 10 t_Table2_c48_19 = true := by
  decide

private def t_Table2_c48_20 : NatCert :=
  .branch 62 t_Table2_c48_18 t_Table2_c48_19

private theorem ok_Table2_c48_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a42418624189209414300440110c328 10 t_Table2_c48_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a42418624189208004300440110c328)
    (m2 := 0x19a42408220089208004300400100c328)
    (m3 := 0x9a42408220089208004300400100c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_18 ok_Table2_c48_19

private def t_Table2_c48_21 : NatCert :=
  .branch 115 t_Table2_c48_17 t_Table2_c48_20

private theorem ok_Table2_c48_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a418624189209414300440110c328 10 t_Table2_c48_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11840410424189209414300440110c328)
    (m2 := 0x11840410404181009414300440110c328)
    (m3 := 0x11840410404181009414100440110c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_17 ok_Table2_c48_20

private def t_Table2_c48_22 : NatCert :=
  .branch 94 t_Table2_c48_16 t_Table2_c48_21

private theorem ok_Table2_c48_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a418664189209414300440110c328 10 t_Table2_c48_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a008200088209414300440110c328)
    (m2 := 0x18a4a008200088208410200440110c328)
    (m3 := 0x18a4a008200088208410200400010c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_16 ok_Table2_c48_21

private def t_Table2_c48_23 : NatCert :=
  .branch 109 t_Table2_c48_15 t_Table2_c48_22

private theorem ok_Table2_c48_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664189209414300440110c328 10 t_Table2_c48_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11840010444189209414300440110c328)
    (m2 := 0x11840010444181001414300440110c328)
    (m3 := 0x11840010444181001414100440110c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_15 ok_Table2_c48_22

private def t_Table2_c48_24 : NatCert :=
  .branch 74 t_Table2_c48_14 t_Table2_c48_23

private theorem ok_Table2_c48_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664189609414300440110c328 10 t_Table2_c48_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618660088008004300440110c328)
    (m2 := 0x19a4a208660088008004300000110c328)
    (m3 := 0x19a4a2086600880080043000001108228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_14 ok_Table2_c48_23

private def t_Table2_c48_25 : NatCert :=
  .branch 26 t_Table2_c48_13 t_Table2_c48_24

private theorem ok_Table2_c48_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664189609414300440510c328 10 t_Table2_c48_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a6186641896094143000400008228)
    (m2 := 0x19a4a6186641896090002000400008228)
    (m3 := 0x19a4a6082640896090002000400008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_13 ok_Table2_c48_24

private def t_Table2_c48_26 : NatCert :=
  .branch 50 t_Table2_c48_12 t_Table2_c48_25

private theorem ok_Table2_c48_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664189609414700440510c328 10 t_Table2_c48_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618664189609000000000510c328)
    (m2 := 0x19a4a6186601896090000000005008228)
    (m3 := 0x9a4a2186601896090000000005008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_12 ok_Table2_c48_25

private def t_Table2_c48_27 : NatCert :=
  .branch 80 t_Table2_c48_11 t_Table2_c48_26

private theorem ok_Table2_c48_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664199609414700440510c328 10 t_Table2_c48_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618260080208014700440510c328)
    (m2 := 0x19a4a218260080208014300000510c328)
    (m3 := 0x19a4a2182600802080143000005008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_11 ok_Table2_c48_26

private def t_Table2_c48_28 : NatCert :=
  .branch 86 t_Table2_c48_10 t_Table2_c48_27

private theorem ok_Table2_c48_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618664599609414700440510c328 10 t_Table2_c48_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a608260088209414700440510c328)
    (m2 := 0x9a4a608260088208404300400510c328)
    (m3 := 0x9a4a6082600882084043004001008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_10 ok_Table2_c48_27

private def t_Table2_c48_29 : NatCert :=
  .branch 114 t_Table2_c48_9 t_Table2_c48_28

private theorem ok_Table2_c48_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4e618664599609414700440510c328 10 t_Table2_c48_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18a00208264599609414700440510c328)
    (m2 := 0x18a00208264099209014700440510c328)
    (m3 := 0x18a00208264099209000600440110c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_9 ok_Table2_c48_28

private def t_Table2_c48_30 : NatCert :=
  .branch 32 t_Table2_c48_8 t_Table2_c48_29

private theorem ok_Table2_c48_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4e618664599609414700450510c328 10 t_Table2_c48_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4e6186645996094142000001008328)
    (m2 := 0x19a4e6186644992090102000001008328)
    (m3 := 0x19a4a2082604992090102000001008328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_8 ok_Table2_c48_29

private def t_Table2_c48_31 : NatCert :=
  .branch 44 t_Table2_c48_7 t_Table2_c48_30

private theorem ok_Table2_c48_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4e618664599609414710450510c328 10 t_Table2_c48_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4e618664599609000200000110c328)
    (m2 := 0x19a4e6186600892090002000001108228)
    (m3 := 0x19a4a2086600892090002000001108228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_7 ok_Table2_c48_30

private def t_Table2_c48_32 : NatCert :=
  .branch 122 t_Table2_c48_6 t_Table2_c48_31

private theorem ok_Table2_c48_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e4e618664599609414710450510c328 10 t_Table2_c48_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x800e208664599609414710450510c328)
    (m2 := 0x800e208624188609414710450510c328)
    (m3 := 0x800e208624188608004300410510c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_6 ok_Table2_c48_31

private def t_Table2_c48_33 : NatCert :=
  .branch 116 t_Table2_c48_5 t_Table2_c48_32

private theorem ok_Table2_c48_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e5e618664599609414710450510c328 10 t_Table2_c48_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a02208264599609414710450510c328)
    (m2 := 0x9a02208224188208414710450510c328)
    (m3 := 0x9a02208224188208404300010510c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_5 ok_Table2_c48_32

private def t_Table2_c48_34 : NatCert :=
  .branch 92 t_Table2_c48_4 t_Table2_c48_33

private theorem ok_Table2_c48_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e5e618674599609414710450510c328 10 t_Table2_c48_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19e5e208200188209414710450510c328)
    (m2 := 0x9a5a208200188208004310450510c328)
    (m3 := 0x9a5a2082001882080043104001008328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_4 ok_Table2_c48_33

private def t_Table2_c48_35 : NatCert :=
  .branch 68 t_Table2_c48_3 t_Table2_c48_34

private theorem ok_Table2_c48_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e5e618674599619414710450510c328 10 t_Table2_c48_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19e5e618674089200004310450510c328)
    (m2 := 0x19e5a208270089200004310040110c328)
    (m3 := 0x9e5a208270089200004310040110c228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_3 ok_Table2_c48_34

private def t_Table2_c48_36 : NatCert :=
  .branch 120 t_Table2_c48_0 t_Table2_c48_35

private theorem ok_Table2_c48_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f5e618674599619414710450510c328 10 t_Table2_c48_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1880a208674599619414710450510c328)
    (m2 := 0x1880a208260489209414710450510c328)
    (m3 := 0x1880a208260489209010210040510c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c48_0 ok_Table2_c48_35

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_48`. -/
theorem Table2_132_chunk_48 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f5e618674599619414710450510c328 10 c = true :=
  ⟨t_Table2_c48_36, ok_Table2_c48_36⟩

private def t_Table2_c49_0 : NatCert :=
  (.leaf [0x365e4c1804266e027c760208740e56043031027d5953030f6702])

private theorem ok_Table2_c49_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3050408042481000004300400100c100 8 t_Table2_c49_0 = true := by
  decide

private def t_Table2_c49_1 : NatCert :=
  (.leaf [
    0x5f537b5d045e367c1804050f2d036e260208740e56044c307603,
    0x71650d1f0459316b070467197d8304])

private theorem ok_Table2_c49_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8385248a0e2481000004320408300e1a0 9 t_Table2_c49_1 = true := by
  decide

private def t_Table2_c49_2 : NatCert :=
  .branch 35 t_Table2_c49_0 t_Table2_c49_1

private theorem ok_Table2_c49_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8385248a0e2481000004320488300e1a0 9 t_Table2_c49_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8385248a0e2481000004300400100e1a0)
    (m2 := 0x8385248a0e2481000004300400100c100)
    (m3 := 0x83050408042481000004300400100c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_0 ok_Table2_c49_1

private def t_Table2_c49_3 : NatCert :=
  (.leaf [0x5f7d537b04831f315904052d0f0330082c260436547c1804747602, 0x7165230d04196b076704])

private theorem ok_Table2_c49_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8385208a082180000004330488300a1a0 9 t_Table2_c49_3 = true := by
  decide

private def t_Table2_c49_4 : NatCert :=
  (.leaf [0x19837d67046b59073104055d0f03185e4c4004806214037c787603, 0x5f01231f0d037165537b04])

private theorem ok_Table2_c49_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9394208a4e2081001000200088310a0a0 9 t_Table2_c49_4 = true := by
  decide

private def t_Table2_c49_5 : NatCert :=
  (.leaf [0x1967837d046b075931045f537b5d04050f2d03224c5e40045680381a04, 0x710123650d1f04])

private theorem ok_Table2_c49_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9280208a0e24810010102200c8600a0a0 9 t_Table2_c49_5 = true := by
  decide

private def t_Table2_c49_6 : NatCert :=
  (.leaf [0x19837d67040d3107035f537b5d04595a02301a2003050f2d035436187c04, 0x1f017165236b04])

private theorem ok_Table2_c49_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8380208a0a6180000004320098700a0a0 9 t_Table2_c49_6 = true := by
  decide

private def t_Table2_c49_7 : NatCert :=
  (.leaf [0x19230d07045f53595d04313002050f2d035e36180320266e037c7602, 0x651f836704716b7d7b04])

private theorem ok_Table2_c49_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8384248a0e2080000004320498300a0a0 9 t_Table2_c49_7 = true := by
  decide

private def t_Table2_c49_8 : NatCert :=
  (.leaf [0x141a0e0804364c401804264a2238045e6e6862047a807c76045d5902, 0x325002205a543004])

private theorem ok_Table2_c49_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114404104661114010145004505104100 8 t_Table2_c49_8 = true := by
  decide

private def t_Table2_c49_9 : NatCert :=
  (.leaf [0x364c401804264a2238045e6e6862047a807c76043159025d0f02, 0x325a0250140e0804201a305404])

private theorem ok_Table2_c49_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440410466111401014700450510c100 9 t_Table2_c49_9 = true := by
  decide

private def t_Table2_c49_10 : NatCert :=
  .branch 45 t_Table2_c49_8 t_Table2_c49_9

private theorem ok_Table2_c49_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11440410466111401014720450510c100 9 t_Table2_c49_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11440410466111401014500450510c100)
    (m2 := 0x114404104661114010145004505104100)
    (m3 := 0x114404104661114010145004505104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_8 ok_Table2_c49_9

private def t_Table2_c49_11 : NatCert :=
  (.leaf [
    0x3630545a044c4022180420682662047a807c7604671f020f2d0503,
    0x1a72020e32143804084a506e04])

private theorem ok_Table2_c49_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444418404111401014520458510c120 9 t_Table2_c49_11 = true := by
  decide

private def t_Table2_c49_12 : NatCert :=
  (.leaf [0x197d530d0465835931047c40185e047b0f2d035008024c76027a3802, 0x676b070323055d03])

private theorem ok_Table2_c49_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x83c4008a062091001010220080300a1a0 9 t_Table2_c49_12 = true := by
  decide

private def t_Table2_c49_13 : NatCert :=
  (.leaf [0x1967837d0431300259535d0354264a03085a361804050f2d03726202, 0x1f650d03236b0703])

private theorem ok_Table2_c49_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200408a426180400004320488300a1a0 9 t_Table2_c49_13 = true := by
  decide

private def t_Table2_c49_14 : NatCert :=
  (.leaf [0x6b5907310405535d037b0f2d036e0168224a0362501403807602, 0x23651f0d046719837d04])

private theorem ok_Table2_c49_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9284049a4220904000002200c8210a0a0 9 t_Table2_c49_14 = true := by
  decide

private def t_Table2_c49_15 : NatCert :=
  (.leaf [0x055d530359316b070440225e4c045a4a027b0f2d0350326e037c7602, 0x65230d1f0467837d03])

private theorem ok_Table2_c49_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8384048a0660914010006200c8000a0a0 9 t_Table2_c49_15 = true := by
  decide

private def t_Table2_c49_16 : NatCert :=
  (.leaf [0x1967837d04236b05070459535d03312d027c185e40040e72024c768003, 0x651f0d037b0f02])

private theorem ok_Table2_c49_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384408a062081001000220088300e0a0 9 t_Table2_c49_16 = true := by
  decide

private def t_Table2_c49_17 : NatCert :=
  (.leaf [0x236b070504197d0d53040f7b2d033214023872020e08504a04807602, 0x6567021f59833104])

private theorem ok_Table2_c49_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9284408a002090400010620088210e1a0 9 t_Table2_c49_17 = true := by
  decide

private def t_Table2_c49_18 : NatCert :=
  (.leaf [0x323031035a18540359537d03670f024a4c684004143862037c807603, 0x50010e726e0804])

private theorem ok_Table2_c49_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x13044418406191401010700000110c100 9 t_Table2_c49_18 = true := by
  decide

private def t_Table2_c49_19 : NatCert :=
  (.leaf [0x65591f8304310d0703537b5d030f052d037630027268028038027c1802, 0x67197d6b04])

private theorem ok_Table2_c49_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384409a022080000010320008300a0a0 9 t_Table2_c49_19 = true := by
  decide

private def t_Table2_c49_20 : NatCert :=
  (.leaf [0x537b5d03190d0703541802404a020f052d034c6862037c727603, 0x677d6b0365591f8304])

private theorem ok_Table2_c49_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8384409a422181401000020008300a0a0 9 t_Table2_c49_20 = true := by
  decide

private def t_Table2_c49_21 : NatCert :=
  (.leaf [
    0x31596b0704184c40220472686e6204807c760353055d030f7b2d03,
    0x650d1f03305a0814040e4a38540467197d8304])

private theorem ok_Table2_c49_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a426181401010320048310e1a0 10 t_Table2_c49_21 = true := by
  decide

private def t_Table2_c49_22 : NatCert :=
  .branch 50 t_Table2_c49_20 t_Table2_c49_21

private theorem ok_Table2_c49_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a426181401010720048310e1a0 10 t_Table2_c49_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a426181401000020008310e1a0)
    (m2 := 0x9384449a422181401000020008300a0a0)
    (m3 := 0x8384409a422181401000020008300a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_20 ok_Table2_c49_21

private def t_Table2_c49_23 : NatCert :=
  .branch 80 t_Table2_c49_19 t_Table2_c49_22

private theorem ok_Table2_c49_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a426191401010720048310e1a0 10 t_Table2_c49_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a022080000010720048310e1a0)
    (m2 := 0x9384409a022080000010320008310e1a0)
    (m3 := 0x9384409a022080000010320008300a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_19 ok_Table2_c49_22

private def t_Table2_c49_24 : NatCert :=
  .branch 35 t_Table2_c49_18 t_Table2_c49_23

private theorem ok_Table2_c49_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a4261914010107200c8310e1a0 10 t_Table2_c49_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a426191401010700000110e1a0)
    (m2 := 0x9384449a426191401010700000110c100)
    (m3 := 0x93044418406191401010700000110c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_18 ok_Table2_c49_23

private def t_Table2_c49_25 : NatCert :=
  .branch 94 t_Table2_c49_17 t_Table2_c49_24

private theorem ok_Table2_c49_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a4661914010107200c8310e1a0 10 t_Table2_c49_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384408a0020904010107200c8310e1a0)
    (m2 := 0x9284408a0020904000106200c8310e1a0)
    (m3 := 0x9284408a002090400010620088210e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_17 ok_Table2_c49_24

private def t_Table2_c49_26 : NatCert :=
  .branch 38 t_Table2_c49_16 t_Table2_c49_25

private theorem ok_Table2_c49_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a4661914010107204c8310e1a0 10 t_Table2_c49_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a466191401000220088300e1a0)
    (m2 := 0x9384449a462081001000220088300e0a0)
    (m3 := 0x9384408a062081001000220088300e0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_16 ok_Table2_c49_25

private def t_Table2_c49_27 : NatCert :=
  .branch 26 t_Table2_c49_15 t_Table2_c49_26

private theorem ok_Table2_c49_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a4661914010107204c8710e1a0 10 t_Table2_c49_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a4661914010107200c8000a0a0)
    (m2 := 0x9384449a4661914010006200c8000a0a0)
    (m3 := 0x9384048a0660914010006200c8000a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_15 ok_Table2_c49_26

private def t_Table2_c49_28 : NatCert :=
  .branch 54 t_Table2_c49_14 t_Table2_c49_27

private theorem ok_Table2_c49_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9384449a4661914010147204c8710e1a0 10 t_Table2_c49_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9384449a4661914000002200c8710e1a0)
    (m2 := 0x9384449a4220904000002200c8210a0a0)
    (m3 := 0x9284049a4220904000002200c8210a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_14 ok_Table2_c49_27

private def t_Table2_c49_29 : NatCert :=
  .branch 122 t_Table2_c49_13 t_Table2_c49_28

private theorem ok_Table2_c49_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c4449a4661914010147204c8710e1a0 10 t_Table2_c49_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200408a4661914010147204c8710e1a0)
    (m2 := 0x8200408a4261804010147204c8710e1a0)
    (m3 := 0x8200408a426180400004320488710e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_13 ok_Table2_c49_28

private def t_Table2_c49_30 : NatCert :=
  .branch 32 t_Table2_c49_12 t_Table2_c49_29

private theorem ok_Table2_c49_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c4449a4661914010147204d8710e1a0 10 t_Table2_c49_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93c4449a466191401014220080300a1a0)
    (m2 := 0x93c4449a466091001010220080300a1a0)
    (m3 := 0x93c4008a062091001010220080300a1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_12 ok_Table2_c49_29

private def t_Table2_c49_31 : NatCert :=
  .branch 95 t_Table2_c49_11 t_Table2_c49_30

private theorem ok_Table2_c49_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c4449a4e61914010147204d8710e1a0 10 t_Table2_c49_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93c444184041114010147204d8710e1a0)
    (m2 := 0x114444184041114010145204d8710e1a0)
    (m3 := 0x11444418404111401014520458510c120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_11 ok_Table2_c49_30

private def t_Table2_c49_32 : NatCert :=
  .branch 113 t_Table2_c49_10 t_Table2_c49_31

private theorem ok_Table2_c49_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c4649a4e61914010147204d8710e1a0 10 t_Table2_c49_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114404104661914010147204d8710e1a0)
    (m2 := 0x114404104661114010147204d8710e1a0)
    (m3 := 0x11440410466111401014720450510e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_10 ok_Table2_c49_31

private def t_Table2_c49_33 : NatCert :=
  .branch 86 t_Table2_c49_7 t_Table2_c49_32

private theorem ok_Table2_c49_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c4649a4e65914010147204d8710e1a0 10 t_Table2_c49_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93c4648a0e20800010147204d8710e1a0)
    (m2 := 0x8384248a0e2080000004320498710e1a0)
    (m3 := 0x8384248a0e2080000004320498300a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_7 ok_Table2_c49_32

private def t_Table2_c49_34 : NatCert :=
  .branch 116 t_Table2_c49_6 t_Table2_c49_33

private theorem ok_Table2_c49_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93c5649a4e65914010147204d8710e1a0 10 t_Table2_c49_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8380208a0e65914010147204d8710e1a0)
    (m2 := 0x8380208a0a61800000147204d8710e1a0)
    (m3 := 0x8380208a0a6180000004320098710e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_6 ok_Table2_c49_33

private def t_Table2_c49_35 : NatCert :=
  .branch 120 t_Table2_c49_5 t_Table2_c49_34

private theorem ok_Table2_c49_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93d5649a4e65914010147204d8710e1a0 10 t_Table2_c49_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9280208a4e65914010147204d8710e1a0)
    (m2 := 0x9280208a0e24810010147204d8710e1a0)
    (m3 := 0x9280208a0e24810010102200c8710e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_5 ok_Table2_c49_34

private def t_Table2_c49_36 : NatCert :=
  .branch 44 t_Table2_c49_4 t_Table2_c49_35

private theorem ok_Table2_c49_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93d5649a4e65914010147304d8710e1a0 10 t_Table2_c49_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93d5649a4e6591401000200088310e1a0)
    (m2 := 0x93d5649a4e2081001000200088310a0a0)
    (m3 := 0x9394208a4e2081001000200088310a0a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_4 ok_Table2_c49_35

private def t_Table2_c49_37 : NatCert :=
  .branch 92 t_Table2_c49_3 t_Table2_c49_36

private theorem ok_Table2_c49_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93d5649a4f65914010147304d8710e1a0 10 t_Table2_c49_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93d5608a0821800010147304d8710e1a0)
    (m2 := 0x8385208a0821800000043304d8710e1a0)
    (m3 := 0x8385208a082180000004330488300a1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_3 ok_Table2_c49_36

private def t_Table2_c49_38 : NatCert :=
  .branch 62 t_Table2_c49_2 t_Table2_c49_37

private theorem ok_Table2_c49_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93d5649a4f65914014147304d8710e1a0 10 t_Table2_c49_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93d5649a4f65810000043204d8710e1a0)
    (m2 := 0x93d5248a0e2481000004320488300e1a0)
    (m3 := 0x8385248a0e2481000004320488300e1a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c49_2 ok_Table2_c49_37

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_49`. -/
theorem Table2_132_chunk_49 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93d5649a4f65914014147304d8710e1a0 10 c = true :=
  ⟨t_Table2_c49_38, ok_Table2_c49_38⟩

private def t_Table2_c50_0 : NatCert :=
  (.leaf [0x7f2702516167031918024401543630037b7c02796d0d031a203e5c04])

private theorem ok_Table2_c50_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a002082101200104041008107002000 8 t_Table2_c50_0 = true := by
  decide

private def t_Table2_c50_1 : NatCert :=
  (.leaf [0x0f03672104190d29710423517b4104300144015436187c041a203e5c04, 0x6d277909042d61397f04])

private theorem ok_Table2_c50_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a022082101200124241228b0700a208 9 t_Table2_c50_1 = true := by
  decide

private def t_Table2_c50_2 : NatCert :=
  .branch 5 t_Table2_c50_0 t_Table2_c50_1

private theorem ok_Table2_c50_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a022082101200124241228b0700a228 9 t_Table2_c50_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a022082101200124241228b07002000)
    (m2 := 0x9a022082101200124041008107002000)
    (m3 := 0x9a022082101200104041008107002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_0 ok_Table2_c50_1

private def t_Table2_c50_3 : NatCert :=
  (.leaf [0x796721036d0309036e4a02730f617f044c5e0222503203787c7603404102])

private theorem ok_Table2_c50_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93486082400114030004000600008208 8 t_Table2_c50_3 = true := by
  decide

private def t_Table2_c50_4 : NatCert :=
  (.leaf [
    0x6d27397f0473676171044a017b5123410440224c5e04506e3203787c7603,
    0x0f0d7909042d05032104])

private theorem ok_Table2_c50_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4a6082400314030204208e0000a228 9 t_Table2_c50_4 = true := by
  decide

private def t_Table2_c50_5 : NatCert :=
  .branch 41 t_Table2_c50_3 t_Table2_c50_4

private theorem ok_Table2_c50_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4a6082400314030204228e0000a228 9 t_Table2_c50_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4a608240031403000400060000a228)
    (m2 := 0x9b4a6082400114030004000600008208)
    (m3 := 0x93486082400114030004000600008208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_3 ok_Table2_c50_4

private def t_Table2_c50_6 : NatCert :=
  (.leaf [0x190d7129040f0305210423517b41047f800256382c03224c405e04, 0x39012d27090361736d6704])

private theorem ok_Table2_c50_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1880a2082404210030300328e0200a228 9 t_Table2_c50_6 = true := by
  decide

private def t_Table2_c50_7 : NatCert :=
  (.leaf [0x30013654180379016d710208264403190d41037c7602])

private theorem ok_Table2_c50_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12422000001000120041004003002100 8 t_Table2_c50_7 = true := by
  decide

private def t_Table2_c50_8 : NatCert :=
  (.leaf [0x302c0254361803392902716102260844032341027b7f79037c7602])

private theorem ok_Table2_c50_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a420002001000120241124801000100 8 t_Table2_c50_8 = true := by
  decide

private def t_Table2_c50_9 : NatCert :=
  (.leaf [0x05712903790f672104517b2341040836302c04191802542644037c7602, 0x736d0d09042761397f04])

private theorem ok_Table2_c50_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a208200120012024112ca0300a320 9 t_Table2_c50_9 = true := by
  decide

private def t_Table2_c50_10 : NatCert :=
  .branch 3 t_Table2_c50_8 t_Table2_c50_9

private theorem ok_Table2_c50_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a208200120012024112ca0300a328 9 t_Table2_c50_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a4a208200120012024112ca03000100)
    (m2 := 0x9a4a2082001200120241124801000100)
    (m3 := 0x9a4a2082001000120241124801000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_8 ok_Table2_c50_9

private def t_Table2_c50_11 : NatCert :=
  .branch 45 t_Table2_c50_7 t_Table2_c50_10

private theorem ok_Table2_c50_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a208200120012024132ca0300a328 9 t_Table2_c50_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a4a208200120012004100400300a328)
    (m2 := 0x9a4a2080001000120041004003002100)
    (m3 := 0x12422000001000120041004003002100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_7 ok_Table2_c50_10

private def t_Table2_c50_12 : NatCert :=
  (.leaf [0x0e200232142608042c38725404230d29037b790221050303807602])

private theorem ok_Table2_c50_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10a440000001000000104124b00106128 8 t_Table2_c50_12 = true := by
  decide

private def t_Table2_c50_13 : NatCert :=
  (.leaf [
    0x390f7f7b042d23210504263862030e1432080420722c5404807602,
    0x5179092704036d7367047129190d04])

private theorem ok_Table2_c50_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a4e208400120000030432cb0210e328 9 t_Table2_c50_13 = true := by
  decide

private def t_Table2_c50_14 : NatCert :=
  .branch 97 t_Table2_c50_12 t_Table2_c50_13

private theorem ok_Table2_c50_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a4e208600120000030432cb0210e328 9 t_Table2_c50_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18a44000000100000030432cb0210e328)
    (m2 := 0x10a44000000100000010412cb0210e328)
    (m3 := 0x10a440000001000000104124b00106128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_12 ok_Table2_c50_13

private def t_Table2_c50_15 : NatCert :=
  (.leaf [0x2d0367210419290d03230541037a80025014322604224c185e04, 0x270902510f797b04397f6d6104])

private theorem ok_Table2_c50_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18e00208240031002020422ce0310a228 9 t_Table2_c50_15 = true := by
  decide

private def t_Table2_c50_16 : NatCert :=
  (.leaf [0x39276d7f040d712903037367210423054103616202191802444a02, 0x2d0f510904])

private theorem ok_Table2_c50_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800a2086000204120200228a0300a228 8 t_Table2_c50_16 = true := by
  decide

private def t_Table2_c50_17 : NatCert :=
  (.leaf [0x0373672104190d712904544a0223054103083618032620446204, 0x2d010f6151090427396d7f04])

private theorem ok_Table2_c50_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800a208600120412024022cb0300a328 9 t_Table2_c50_17 = true := by
  decide

private def t_Table2_c50_18 : NatCert :=
  .branch 48 t_Table2_c50_16 t_Table2_c50_17

private theorem ok_Table2_c50_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800a208600120412024122cb0300a328 9 t_Table2_c50_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x800a2086001204120200228a0300a328)
    (m2 := 0x800a2086000204120200228a0300a228)
    (m3 := 0x800a2086000204120200228a0300a228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_16 ok_Table2_c50_17

private def t_Table2_c50_19 : NatCert :=
  (.leaf [0x184c5e037301710d190338015608027c7602390502])

private theorem ok_Table2_c50_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104a0000404010000300000003002120 8 t_Table2_c50_19 = true := by
  decide

private def t_Table2_c50_20 : NatCert :=
  (.leaf [0x3036322c0408266e440438623e140468224c5e04807c76030501181902, 0x544a0e5604])

private theorem ok_Table2_c50_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110404104405014104145104403104120 8 t_Table2_c50_20 = true := by
  decide

private def t_Table2_c50_21 : NatCert :=
  (.leaf [0x6844623e043208145604224c5e1804807c76030d711903383902052102, 0x26305436042c4a0e6e04])

private theorem ok_Table2_c50_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110424104405014104345104603106120 9 t_Table2_c50_21 = true := by
  decide

private def t_Table2_c50_22 : NatCert :=
  .branch 115 t_Table2_c50_20 t_Table2_c50_21

private theorem ok_Table2_c50_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104a4104405014104345104603106120 9 t_Table2_c50_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110404104405014104345104603106120)
    (m2 := 0x110404104405014104345104603106120)
    (m3 := 0x110404104405014104145104403106120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_20 ok_Table2_c50_21

private def t_Table2_c50_23 : NatCert :=
  .branch 32 t_Table2_c50_19 t_Table2_c50_22

private theorem ok_Table2_c50_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1104a4104405014104345104703106120 9 t_Table2_c50_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1104a4104405014104340000003002120)
    (m2 := 0x1104a4104404010000300000003002120)
    (m3 := 0x1104a0000404010000300000003002120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_19 ok_Table2_c50_22

private def t_Table2_c50_24 : NatCert :=
  (.leaf [0x4c5e022971023961027c760218140223410262804403050302])

private theorem ok_Table2_c50_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110420006400010120200020801100028 8 t_Table2_c50_24 = true := by
  decide

private def t_Table2_c50_25 : NatCert :=
  (.leaf [0x7303672104190d712904052341034c5e027c760218140280624403, 0x0f7b397f04616d270904])

private theorem ok_Table2_c50_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1984a2086400010120200028a0310a228 9 t_Table2_c50_25 = true := by
  decide

private def t_Table2_c50_26 : NatCert :=
  .branch 121 t_Table2_c50_24 t_Table2_c50_25

private theorem ok_Table2_c50_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2086400010120200028a0310a228 9 t_Table2_c50_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110420006400010120200028a0310a228)
    (m2 := 0x110420006400010120200028a0310a228)
    (m3 := 0x11042000640001012020002080310a228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_24 ok_Table2_c50_25

private def t_Table2_c50_27 : NatCert :=
  (.leaf [0x565008030f7b797f046d736703044c185e03190d712904052341037c7602, 0x2d27096104393802])

private theorem ok_Table2_c50_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a208240411002030022880300a328 9 t_Table2_c50_27 = true := by
  decide

private def t_Table2_c50_28 : NatCert :=
  (.leaf [0x0903022721790308326e032d0f7f3904682202621402804c76034101])

private theorem ok_Table2_c50_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x182404104000010020204208600108308 8 t_Table2_c50_28 = true := by
  decide

private def t_Table2_c50_29 : NatCert :=
  (.leaf [0x73672103042d05392904626e0268220223190d410432081403804c7603, 0x6d270961040f7b7f7904])

private theorem ok_Table2_c50_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a486186000010020204228e0210a328 9 t_Table2_c50_29 = true := by
  decide

private def t_Table2_c50_30 : NatCert :=
  .branch 113 t_Table2_c50_28 t_Table2_c50_29

private theorem ok_Table2_c50_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18a4a6186000010020204228e0210a328 9 t_Table2_c50_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x182404104000010020204228e0210a328)
    (m2 := 0x182404104000010020204228e0210a328)
    (m3 := 0x18240410400001002020420860010a328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_28 ok_Table2_c50_29

private def t_Table2_c50_31 : NatCert :=
  (.leaf [0x384a225604506e32036862443e044c36185e04712902234102807c7603, 0x6d27020814302604])

private theorem ok_Table2_c50_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11042610440411412414502cc01100100 9 t_Table2_c50_31 = true := by
  decide

private def t_Table2_c50_32 : NatCert :=
  (.leaf [0x71297b03736721030419790d032305410362383e03224c5e03807c7603, 0x2d3902276d617f04])

private theorem ok_Table2_c50_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2086400010024300228e02002028 9 t_Table2_c50_32 = true := by
  decide

private def t_Table2_c50_33 : NatCert :=
  (.leaf [0x39017129026162025e18024c684a037c76022341027b7f7903])

private theorem ok_Table2_c50_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a420106400014020200020801000000 8 t_Table2_c50_33 = true := by
  decide

private def t_Table2_c50_34 : NatCert :=
  (.leaf [0x367c0239011822022971020e4a023076022341027b7f7903])

private theorem ok_Table2_c50_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a420000000004020241020c01004000 8 t_Table2_c50_34 = true := by
  decide

private def t_Table2_c50_35 : NatCert :=
  (.leaf [0x7c36020e1402392902307602716102806e44037f79027b4102])

private theorem ok_Table2_c50_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424002000000120241020000104000 8 t_Table2_c50_35 = true := by
  decide

private def t_Table2_c50_36 : NatCert :=
  (.leaf [0x1438803e045e367c18043929024c3076037161027f79027b234103, 0x4a500e56044468266e04])

private theorem ok_Table2_c50_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424102404114124341024801104000 9 t_Table2_c50_36 = true := by
  decide

private def t_Table2_c50_37 : NatCert :=
  .branch 34 t_Table2_c50_35 t_Table2_c50_36

private theorem ok_Table2_c50_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424102404114124341024c01104000 9 t_Table2_c50_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a424102404114124341020000104000)
    (m2 := 0x19a424102400000120241020000104000)
    (m3 := 0x19a424002000000120241020000104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_35 ok_Table2_c50_36

private def t_Table2_c50_38 : NatCert :=
  .branch 98 t_Table2_c50_34 t_Table2_c50_37

private theorem ok_Table2_c50_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424106404114124341024c01104000 9 t_Table2_c50_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a420000000014124341024c01104000)
    (m2 := 0x9a420000000004020241024c01104000)
    (m3 := 0x9a420000000004020241020c01004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_34 ok_Table2_c50_37

private def t_Table2_c50_39 : NatCert :=
  .branch 50 t_Table2_c50_33 t_Table2_c50_38

private theorem ok_Table2_c50_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424106404114124345024c01104000 9 t_Table2_c50_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a424106404114020200020801104000)
    (m2 := 0x19a424106400014020200020801000000)
    (m3 := 0x9a420106400014020200020801000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_33 ok_Table2_c50_38

private def t_Table2_c50_40 : NatCert :=
  (.leaf [0x79190d090473672d2104230541037c185e03560e024c7602803e02, 0x6d39617f04717b2903])

private theorem ok_Table2_c50_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a2082404010024200220a03006220 9 t_Table2_c50_40 = true := by
  decide

private def t_Table2_c50_41 : NatCert :=
  (.leaf [0x0e140262446e036d61270904190d712904303602054102807c7603, 0x2d397b7f0479736703])

private theorem ok_Table2_c50_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a6086000000120241228002106220 9 t_Table2_c50_41 = true := by
  decide

private def t_Table2_c50_42 : NatCert :=
  (.leaf [0x796d0d0904732d672104230541035e62021918024c684a037c7602, 0x3961277f04717b2903])

private theorem ok_Table2_c50_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4a2186400014020200228a03002220 9 t_Table2_c50_42 = true := by
  decide

private def t_Table2_c50_43 : NatCert :=
  (.leaf [
    0x506e0e4a04616d27090473796721045e367c1804230541034c307603,
    0x805638140444683e62042d7b397f04190d712904])

private theorem ok_Table2_c50_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a6186404114124341228a03106220 10 t_Table2_c50_43 = true := by
  decide

private def t_Table2_c50_44 : NatCert :=
  .branch 50 t_Table2_c50_42 t_Table2_c50_43

private theorem ok_Table2_c50_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a6186404114124345228a03106220 10 t_Table2_c50_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a6186404114020200228a03106220)
    (m2 := 0x19a4a6186400014020200228a03002220)
    (m3 := 0x9a4a2186400014020200228a03002220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_42 ok_Table2_c50_43

private def t_Table2_c50_45 : NatCert :=
  .branch 34 t_Table2_c50_41 t_Table2_c50_44

private theorem ok_Table2_c50_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a6186404114124345228e03106220 10 t_Table2_c50_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a6186404114124341228002106220)
    (m2 := 0x19a4a6186400000120241228002106220)
    (m3 := 0x19a4a6086000000120241228002106220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_41 ok_Table2_c50_44

private def t_Table2_c50_46 : NatCert :=
  .branch 38 t_Table2_c50_40 t_Table2_c50_45

private theorem ok_Table2_c50_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640411412434522ce03106220 10 t_Table2_c50_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a6186404114124200220a03006220)
    (m2 := 0x19a4a6186404010024200220a03006220)
    (m3 := 0x19a4a2082404010024200220a03006220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_40 ok_Table2_c50_45

private def t_Table2_c50_47 : NatCert :=
  .branch 3 t_Table2_c50_39 t_Table2_c50_46

private theorem ok_Table2_c50_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640411412434522ce03106228 10 t_Table2_c50_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618640411412434522ce03104000)
    (m2 := 0x19a4a6186404114124345024c01104000)
    (m3 := 0x19a4a6186404114124345024c01104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_39 ok_Table2_c50_46

private def t_Table2_c50_48 : NatCert :=
  .branch 8 t_Table2_c50_32 t_Table2_c50_47

private theorem ok_Table2_c50_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640411412434522ce03106328 10 t_Table2_c50_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618640411412434522ce02002028)
    (m2 := 0x19a4a6186404114124300228e02002028)
    (m3 := 0x19a4a6186400010024300228e02002028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_32 ok_Table2_c50_47

private def t_Table2_c50_49 : NatCert :=
  .branch 15 t_Table2_c50_31 t_Table2_c50_48

private theorem ok_Table2_c50_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640411412434522ce0310e328 10 t_Table2_c50_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618640411412434522cc01100100)
    (m2 := 0x19a4a618640411412414502cc01100100)
    (m3 := 0x19a4a610440411412414502cc01100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_31 ok_Table2_c50_48

private def t_Table2_c50_50 : NatCert :=
  .branch 84 t_Table2_c50_30 t_Table2_c50_49

private theorem ok_Table2_c50_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640511412434522ce0310e328 10 t_Table2_c50_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618600001002434522ce0310e328)
    (m2 := 0x18a4a6186000010020204228e0310e328)
    (m3 := 0x18a4a6186000010020204228e0210a328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_30 ok_Table2_c50_49

private def t_Table2_c50_51 : NatCert :=
  .branch 32 t_Table2_c50_27 t_Table2_c50_50

private theorem ok_Table2_c50_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640511412434522cf0310e328 10 t_Table2_c50_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618640511412434022880300a328)
    (m2 := 0x19a4a618640411002030022880300a328)
    (m3 := 0x19a4a208240411002030022880300a328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_27 ok_Table2_c50_50

private def t_Table2_c50_52 : NatCert :=
  .branch 44 t_Table2_c50_26 t_Table2_c50_51

private theorem ok_Table2_c50_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640511412434532cf0310e328 10 t_Table2_c50_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a6186405114120200028a0310e328)
    (m2 := 0x19a4a6186400010120200028a0310a228)
    (m3 := 0x19a4a2086400010120200028a0310a228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_26 ok_Table2_c50_51

private def t_Table2_c50_53 : NatCert :=
  .branch 81 t_Table2_c50_23 t_Table2_c50_52

private theorem ok_Table2_c50_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a4a618640531412434532cf0310e328 10 t_Table2_c50_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19a4a618440501410434532cf0310e328)
    (m2 := 0x1104a410440501410434510470310e328)
    (m3 := 0x1104a4104405014104345104703106120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_23 ok_Table2_c50_52

private def t_Table2_c50_54 : NatCert :=
  .branch 122 t_Table2_c50_18 t_Table2_c50_53

private theorem ok_Table2_c50_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e4a618640531412434532cf0310e328 10 t_Table2_c50_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x800a208640531412434532cf0310e328)
    (m2 := 0x800a208600120412434532cf0310e328)
    (m3 := 0x800a208600120412024122cb0310e328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_18 ok_Table2_c50_53

private def t_Table2_c50_55 : NatCert :=
  .branch 114 t_Table2_c50_15 t_Table2_c50_54

private theorem ok_Table2_c50_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e4e618640531412434532cf0310e328 10 t_Table2_c50_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18e00208240531412434532cf0310e328)
    (m2 := 0x18e00208240031002034532cf0310e328)
    (m3 := 0x18e00208240031002020422ce0310e328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_15 ok_Table2_c50_54

private def t_Table2_c50_56 : NatCert :=
  .branch 64 t_Table2_c50_14 t_Table2_c50_55

private theorem ok_Table2_c50_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e4e618640531413434532cf0310e328 10 t_Table2_c50_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19e4e618640520000030432cf0310e328)
    (m2 := 0x19e4e208600120000030432cb0210e328)
    (m3 := 0x18a4e208600120000030432cb0210e328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_14 ok_Table2_c50_55

private def t_Table2_c50_57 : NatCert :=
  .branch 92 t_Table2_c50_11 t_Table2_c50_56

private theorem ok_Table2_c50_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19e4e618650531413434532cf0310e328 10 t_Table2_c50_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19e4e208200120013434532cf0310e328)
    (m2 := 0x9a4a208200120012024132cf0310e328)
    (m3 := 0x9a4a208200120012024132ca0300a328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_11 ok_Table2_c50_56

private def t_Table2_c50_58 : NatCert :=
  .branch 120 t_Table2_c50_6 t_Table2_c50_57

private theorem ok_Table2_c50_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f4e618650531413434532cf0310e328 10 t_Table2_c50_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1880a208650531413434532cf0310e328)
    (m2 := 0x1880a208240421003434532cf0310e328)
    (m3 := 0x1880a2082404210030300328e0310e328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_6 ok_Table2_c50_57

private def t_Table2_c50_59 : NatCert :=
  .branch 26 t_Table2_c50_5 t_Table2_c50_58

private theorem ok_Table2_c50_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f4e618650531413434532cf0710e328 10 t_Table2_c50_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19f4e6186505314134345228e0000a228)
    (m2 := 0x19f4e6186505314030204228e0000a228)
    (m3 := 0x19f4a6082400314030204228e0000a228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_5 ok_Table2_c50_58

private def t_Table2_c50_60 : NatCert :=
  .branch 116 t_Table2_c50_2 t_Table2_c50_59

private theorem ok_Table2_c50_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f5e618650531413434532cf0710e328 10 t_Table2_c50_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a02208250531413434532cf0710e328)
    (m2 := 0x9a02208210120012434532cf0710e328)
    (m3 := 0x9a022082101200124241228b0710e328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c50_2 ok_Table2_c50_59

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_50`. -/
theorem Table2_132_chunk_50 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19f5e618650531413434532cf0710e328 10 c = true :=
  ⟨t_Table2_c50_60, ok_Table2_c50_60⟩

end ForbiddenDifferences
