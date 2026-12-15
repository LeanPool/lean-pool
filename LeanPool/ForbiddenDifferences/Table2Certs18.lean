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
# Branch-and-Bound Certificates for Table2 (Part 18)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c40_0 : NatCert :=
  (.leaf [0x3b650d4704416b075f04532f2903777d83790467514b0304595a02148002, 0x1301])

private theorem ok_Table2_c40_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9228008a0860a08820800820000182088 8 t_Table2_c40_0 = true := by
  decide

private def t_Table2_c40_1 : NatCert :=
  (.leaf [
    0x53772f2904514b79035e4c40180407670303505a26037a14328004,
    0x13236b41040d3b65470483597d5f04])

private theorem ok_Table2_c40_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9268008a0c60b18830804824801182088 9 t_Table2_c40_1 = true := by
  decide

private def t_Table2_c40_2 : NatCert :=
  .branch 34 t_Table2_c40_0 t_Table2_c40_1

private theorem ok_Table2_c40_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9268008a0c60b18830804824c01182088 9 t_Table2_c40_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9268008a0c60b18830800820000182088)
    (m2 := 0x9268008a0c60a08820800820000182088)
    (m3 := 0x9228008a0860a08820800820000182088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_0 ok_Table2_c40_1

private def t_Table2_c40_3 : NatCert :=
  (.leaf [0x5f7d835904712f532904674b510304405e024c80022256382c04, 0x41012347656b04133b0d0704])

private theorem ok_Table2_c40_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200208a0c24a18830900920c00082088 9 t_Table2_c40_3 = true := by
  decide

private def t_Table2_c40_4 : NatCert :=
  (.leaf [0x307602365e7c1804206802715f5303803802674b02])

private theorem ok_Table2_c40_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110420180c00808000141000101000000 8 t_Table2_c40_4 = true := by
  decide

private def t_Table2_c40_5 : NatCert :=
  (.leaf [0x5f01412347033001365e7c18042068028038024b0302])

private theorem ok_Table2_c40_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110000100c00008820141000901000008 8 t_Table2_c40_5 = true := by
  decide

private def t_Table2_c40_6 : NatCert :=
  (.leaf [0x2f7d02307602367c5e18044b7902070302206802803802])

private theorem ok_Table2_c40_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x132400100400008000141800101000088 8 t_Table2_c40_6 = true := by
  decide

private def t_Table2_c40_7 : NatCert :=
  (.leaf [0x2f6b02307602365e7c1804206802598302674b02803802])

private theorem ok_Table2_c40_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x910400980420008000141800101000000 8 t_Table2_c40_7 = true := by
  decide

private def t_Table2_c40_8 : NatCert :=
  (.leaf [0x71475329047d837903674b0303307602365e7c1804206802803802, 0x2f416b23045f3b075904])

private theorem ok_Table2_c40_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932420980c20808820941820901000088 9 t_Table2_c40_8 = true := by
  decide

private def t_Table2_c40_9 : NatCert :=
  .branch 13 t_Table2_c40_7 t_Table2_c40_8

private theorem ok_Table2_c40_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932420980c20808820941820901002088 9 t_Table2_c40_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932420980c20808820941820901000000)
    (m2 := 0x932420980c20808800141800101000000)
    (m3 := 0x932420980420008000141800101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_7 ok_Table2_c40_8

private def t_Table2_c40_10 : NatCert :=
  .branch 101 t_Table2_c40_6 t_Table2_c40_9

private theorem ok_Table2_c40_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9324209a0c20808820941820901002088 9 t_Table2_c40_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932400100400008820941820901002088)
    (m2 := 0x132400100400008000141820901002088)
    (m3 := 0x132400100400008000141800101000088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_6 ok_Table2_c40_9

private def t_Table2_c40_11 : NatCert :=
  .branch 119 t_Table2_c40_5 t_Table2_c40_10

private theorem ok_Table2_c40_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932c209a0c20808820941820901002088 9 t_Table2_c40_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x110000100c20808820941820901002088)
    (m2 := 0x110000100c00008820941820901002088)
    (m3 := 0x110000100c00008820141000901002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_5 ok_Table2_c40_10

private def t_Table2_c40_12 : NatCert :=
  .branch 19 t_Table2_c40_4 t_Table2_c40_11

private theorem ok_Table2_c40_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932c209a0c20808820941820901082088 9 t_Table2_c40_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932c209a0c20808820941820101000000)
    (m2 := 0x932c209a0c20808000141000101000000)
    (m3 := 0x932c20180c00808000141000101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_4 ok_Table2_c40_11

private def t_Table2_c40_13 : NatCert :=
  (.leaf [0x300144015436187c045a203e5c0453715f0367514b03])

private theorem ok_Table2_c40_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10020080941a08104041000101000000 8 t_Table2_c40_13 = true := by
  decide

private def t_Table2_c40_14 : NatCert :=
  (.leaf [0x300144015a203e5c042f596b035436187c044b5102678302])

private theorem ok_Table2_c40_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x810000880161208104041800101000000 8 t_Table2_c40_14 = true := by
  decide

private def t_Table2_c40_15 : NatCert :=
  (.leaf [
    0x6b23474104777d8379042f300267514b030444015436187c045a203e5c04,
    0x29657153043b59075f04])

private theorem ok_Table2_c40_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8328208a0961a08924841820901000088 9 t_Table2_c40_15 = true := by
  decide

private def t_Table2_c40_16 : NatCert :=
  .branch 13 t_Table2_c40_14 t_Table2_c40_15

private theorem ok_Table2_c40_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8328208a0961a08924841820901002088 9 t_Table2_c40_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8328208a0961a08924841820901000000)
    (m2 := 0x8328208a0961a08904041800101000000)
    (m3 := 0x832820880161208104041800101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_14 ok_Table2_c40_15

private def t_Table2_c40_17 : NatCert :=
  .branch 19 t_Table2_c40_13 t_Table2_c40_16

private theorem ok_Table2_c40_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8328208a0961a08924841820901082088 9 t_Table2_c40_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8328208a0961a08924841820101000000)
    (m2 := 0x8328208a0961a08104041000101000000)
    (m3 := 0x832820080941a08104041000101000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_13 ok_Table2_c40_16

private def t_Table2_c40_18 : NatCert :=
  (.leaf [0x5e30404c04185a0803686e20037c760267514b03535f7103])

private theorem ok_Table2_c40_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10424180c40a18010001000101000100 8 t_Table2_c40_18 = true := by
  decide

private def t_Table2_c40_19 : NatCert :=
  (.leaf [0x5a3008035e184c03686e2003767c027901712902775902670302])

private theorem ok_Table2_c40_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12c24180460010000001020101000108 8 t_Table2_c40_19 = true := by
  decide

private def t_Table2_c40_20 : NatCert :=
  (.leaf [0x5e30404c045a180803686e2003767c0279014b5103033b5902])

private theorem ok_Table2_c40_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12404100460218010801000101000108 8 t_Table2_c40_20 = true := by
  decide

private def t_Table2_c40_21 : NatCert :=
  (.leaf [
    0x2f6b232904777d8379045a081803674b5103047c7602686e2003,
    0x5f0d073b04304c5e40046547535904])

private theorem ok_Table2_c40_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c049a0c60a18810801820901002188 9 t_Table2_c40_21 = true := by
  decide

private def t_Table2_c40_22 : NatCert :=
  .branch 113 t_Table2_c40_20 t_Table2_c40_21

private theorem ok_Table2_c40_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c249a0c60a18810801820901002188 9 t_Table2_c40_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x12404100460a18810801820901002188)
    (m2 := 0x12404100460218010801820901002188)
    (m3 := 0x12404100460218010801000101002188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_20 ok_Table2_c40_21

private def t_Table2_c40_23 : NatCert :=
  .branch 65 t_Table2_c40_19 t_Table2_c40_22

private theorem ok_Table2_c40_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c249a0c60a18830801820901002188 9 t_Table2_c40_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x832c249a0c60010000001020901002188)
    (m2 := 0x832c24180460010000001020101000188)
    (m3 := 0x12c24180460010000001020101000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_19 ok_Table2_c40_22

private def t_Table2_c40_24 : NatCert :=
  .branch 19 t_Table2_c40_18 t_Table2_c40_23

private theorem ok_Table2_c40_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c249a0c60a18830801820901082188 9 t_Table2_c40_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x832c249a0c60a18830801820101000100)
    (m2 := 0x832c249a0c60a18010001000101000100)
    (m3 := 0x832c24180c40a18010001000101000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_18 ok_Table2_c40_23

private def t_Table2_c40_25 : NatCert :=
  (.leaf [
    0x712f532904777d837904674b5103044c405e18047a7c7603560802,
    0x13413b030d65234704076b5f5904])

private theorem ok_Table2_c40_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x836c208a0c24a18830800820801082188 9 t_Table2_c40_25 = true := by
  decide

private def t_Table2_c40_26 : NatCert :=
  (.leaf [0x715f53035e367c180467514b03307602266e023e01])

private theorem ok_Table2_c40_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10424080c00a08004041004001000000 8 t_Table2_c40_26 = true := by
  decide

private def t_Table2_c40_27 : NatCert :=
  (.leaf [0x470141235f0330015e367c1804514b0303266e023e01])

private theorem ok_Table2_c40_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10004000c00208824041004801000008 8 t_Table2_c40_27 = true := by
  decide

private def t_Table2_c40_28 : NatCert :=
  (.leaf [0x514b0223472965040307025e361803266e023076023e01])

private theorem ok_Table2_c40_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x404020400208804041024801000088 8 t_Table2_c40_28 = true := by
  decide

private def t_Table2_c40_29 : NatCert :=
  (.leaf [0x532f712904653b5f59040703025e7c361804307602266e023e01, 0x236b474104])

private theorem ok_Table2_c40_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10424820c20800824841824801000088 8 t_Table2_c40_29 = true := by
  decide

private def t_Table2_c40_30 : NatCert :=
  (.leaf [0x0d537129045f3b835904514b6703045e7c361804307602266e023e01, 0x654723032f6b074104])

private theorem ok_Table2_c40_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8104248a0c20a08824841824801002088 9 t_Table2_c40_30 = true := by
  decide

private def t_Table2_c40_31 : NatCert :=
  .branch 121 t_Table2_c40_29 t_Table2_c40_30

private theorem ok_Table2_c40_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8124248a0c20a08824841824801002088 9 t_Table2_c40_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10424820c20a08824841824801002088)
    (m2 := 0x10424820c20800824841824801002088)
    (m3 := 0x10424820c20800824841824801002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_29 ok_Table2_c40_30

private def t_Table2_c40_32 : NatCert :=
  .branch 125 t_Table2_c40_28 t_Table2_c40_31

private theorem ok_Table2_c40_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8324248a0c20a08824841824801002088 9 t_Table2_c40_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4040a0c20a08824841824801002088)
    (m2 := 0x404020400208824841824801002088)
    (m3 := 0x404020400208804041024801002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_28 ok_Table2_c40_31

private def t_Table2_c40_33 : NatCert :=
  .branch 119 t_Table2_c40_27 t_Table2_c40_32

private theorem ok_Table2_c40_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c248a0c20a08824841824801002088 9 t_Table2_c40_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10004000c20a08824841824801002088)
    (m2 := 0x10004000c00208824841824801002088)
    (m3 := 0x10004000c00208824041004801002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_27 ok_Table2_c40_32

private def t_Table2_c40_34 : NatCert :=
  .branch 19 t_Table2_c40_26 t_Table2_c40_33

private theorem ok_Table2_c40_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832c248a0c20a08824841824801082088 9 t_Table2_c40_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x832c248a0c20a08824841824001000000)
    (m2 := 0x832c248a0c20a08004041004001000000)
    (m3 := 0x832c24080c00a08004041004001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_26 ok_Table2_c40_33

private def t_Table2_c40_35 : NatCert :=
  (.leaf [0x416b072f0465715f5304137783790467514b0304232202684c62036e0e02, 0x0d3b472904])

private theorem ok_Table2_c40_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8028249a4800a18820800820c00086088 8 t_Table2_c40_35 = true := by
  decide

private def t_Table2_c40_36 : NatCert :=
  (.leaf [
    0x65715f5304777d83790467514b0304684022034c8062037a6e0e03,
    0x4147020d133b0704236b2f2904])

private theorem ok_Table2_c40_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9268249a4800a18830800820c00086088 9 t_Table2_c40_36 = true := by
  decide

private def t_Table2_c40_37 : NatCert :=
  .branch 124 t_Table2_c40_35 t_Table2_c40_36

private theorem ok_Table2_c40_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9368249a4800a18830800820c00086088 9 t_Table2_c40_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8028249a4800a18830800820c00086088)
    (m2 := 0x8028249a4800a18830800820c00086088)
    (m3 := 0x8028249a4800a18820800820c00086088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_35 ok_Table2_c40_36

private def t_Table2_c40_38 : NatCert :=
  (.leaf [0x3e01324426034a082c0e0467514b03715302807602])

private theorem ok_Table2_c40_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100420080000a0c104004104000004100 8 t_Table2_c40_38 = true := by
  decide

private def t_Table2_c40_39 : NatCert :=
  (.leaf [0x4401323e1403264a082c046b2f024b675103598302807602])

private theorem ok_Table2_c40_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90040088002020c104004904000100100 8 t_Table2_c40_39 = true := by
  decide

private def t_Table2_c40_40 : NatCert :=
  (.leaf [
    0x4765535904777d8379044426024a2c3e033208140e04674b510304807602,
    0x413b2f0704716b232904])

private theorem ok_Table2_c40_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922c208a0020a0c924804924800104188 9 t_Table2_c40_40 = true := by
  decide

private def t_Table2_c40_41 : NatCert :=
  .branch 13 t_Table2_c40_39 t_Table2_c40_40

private theorem ok_Table2_c40_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922c208a0020a0c924804924800106188 9 t_Table2_c40_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x922c208a0020a0c924804924800100100)
    (m2 := 0x922c208a0020a0c904004904000100100)
    (m3 := 0x922c2088002020c104004904000100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_39 ok_Table2_c40_40

private def t_Table2_c40_42 : NatCert :=
  .branch 19 t_Table2_c40_38 t_Table2_c40_41

private theorem ok_Table2_c40_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922c208a0020a0c924804924800186188 9 t_Table2_c40_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x922c208a0020a0c924804924000004100)
    (m2 := 0x922c208a0020a0c104004104000004100)
    (m3 := 0x922c20080000a0c104004104000004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_38 ok_Table2_c40_41

private def t_Table2_c40_43 : NatCert :=
  (.leaf [0x41235f03404c1822042c36543004683e4462047a807c034b510303, 0x264a6e0804470132145c0e04])

private theorem ok_Table2_c40_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11400410490121c934045104c01104108 9 t_Table2_c40_43 = true := by
  decide

private def t_Table2_c40_44 : NatCert :=
  (.leaf [
    0x6b5f590704137d837904143032030e54361804514b03037c807603,
    0x4123020d473b65042f71532904])

private theorem ok_Table2_c40_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932420820821a08820845820801186088 9 t_Table2_c40_44 = true := by
  decide

private def t_Table2_c40_45 : NatCert :=
  (.leaf [0x4a3e2c2204266e446204365418037a807c76042f6b024b675103598302, 0x404c5c033230140804])

private theorem ok_Table2_c40_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91440488412121c114045904401100100 9 t_Table2_c40_45 = true := by
  decide

private def t_Table2_c40_46 : NatCert :=
  (.leaf [0x837d595f0465715329042f3002514b670304084a025436180326446203, 0x236b470341133b0704])

private theorem ok_Table2_c40_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200208a4821a0c920841824801080188 9 t_Table2_c40_46 = true := by
  decide

private def t_Table2_c40_47 : NatCert :=
  (.leaf [0x401802544a027c76026b23027153024c62027901670302])

private theorem ok_Table2_c40_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12420884001814010000000801000008 8 t_Table2_c40_47 = true := by
  decide

private def t_Table2_c40_48 : NatCert :=
  (.leaf [0x302c0254361803260844037c76026b23027153027901670302])

private theorem ok_Table2_c40_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12420880001800100041104801000108 8 t_Table2_c40_48 = true := by
  decide

private def t_Table2_c40_49 : NatCert :=
  (.leaf [0x0818140e04266e446204807c7603716b23035453020301677902, 0x36404c30044a3e222c04])

private theorem ok_Table2_c40_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112424884001814114041104c01104108 9 t_Table2_c40_49 = true := by
  decide

private def t_Table2_c40_50 : NatCert :=
  .branch 92 t_Table2_c40_48 t_Table2_c40_49

private theorem ok_Table2_c40_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112424884101814114041104c01104108 9 t_Table2_c40_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x112420880001800114041104c01104108)
    (m2 := 0x12420880001800100041104c01104108)
    (m3 := 0x12420880001800100041104801000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_48 ok_Table2_c40_49

private def t_Table2_c40_51 : NatCert :=
  .branch 50 t_Table2_c40_47 t_Table2_c40_50

private theorem ok_Table2_c40_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112424884101814114045104c01104108 9 t_Table2_c40_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x112424884101814010000000801104108)
    (m2 := 0x112424884001814010000000801000008)
    (m3 := 0x12420884001814010000000801000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_47 ok_Table2_c40_50

private def t_Table2_c40_52 : NatCert :=
  (.leaf [0x4a6e4044040e365418045c3e1462044b510223472965044c807603070302, 0x32220208262c3004])

private theorem ok_Table2_c40_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10040402410121c914045124c01104188 9 t_Table2_c40_52 = true := by
  decide

private def t_Table2_c40_53 : NatCert :=
  (.leaf [0x6e2c080e044c40221804443e6203807c76034b67510353715f03, 0x4a01325c023654263004])

private theorem ok_Table2_c40_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110424084901a1c114045104401004100 9 t_Table2_c40_53 = true := by
  decide

private def t_Table2_c40_54 : NatCert :=
  (.leaf [0x54180265835f5904532f7129044c62027c76024b51790307670303, 0x404a02236b474104])

private theorem ok_Table2_c40_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8124208a4821a1c830000820801000088 9 t_Table2_c40_54 = true := by
  decide

private def t_Table2_c40_55 : NatCert :=
  (.leaf [0x26362c300408140e18044a3e445404807c76035359027901670302, 0x626e02404c5c03])

private theorem ok_Table2_c40_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112404084121814114041104001104108 9 t_Table2_c40_55 = true := by
  decide

private def t_Table2_c40_56 : NatCert :=
  (.leaf [0x6b5f59070471532f29043076027c1836038379026751030314806203, 0x65414703])

private theorem ok_Table2_c40_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124208a4820a00820041820001100088 9 t_Table2_c40_56 = true := by
  decide

private def t_Table2_c40_57 : NatCert :=
  (.leaf [0x716b2f29042c0e0208266e4404143e0207030267517903547c02, 0x5341470365595f8304])

private theorem ok_Table2_c40_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8120248a0821a00924000924000104188 9 t_Table2_c40_57 = true := by
  decide

private def t_Table2_c40_58 : NatCert :=
  (.leaf [
    0x65835f5904403e5c22046b2f712904514b7903807c760307670303,
    0x54362c3004534741030814180e04266e624404])

private theorem ok_Table2_c40_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a08934041924401104188 10 t_Table2_c40_58 = true := by
  decide

private def t_Table2_c40_59 : NatCert :=
  .branch 76 t_Table2_c40_57 t_Table2_c40_58

private theorem ok_Table2_c40_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a18934041924401104188 10 t_Table2_c40_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9124248a4821a00924041924401104188)
    (m2 := 0x8120248a0821a00924000924000104188)
    (m3 := 0x8120248a0821a00924000924000104188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_57 ok_Table2_c40_58

private def t_Table2_c40_60 : NatCert :=
  .branch 74 t_Table2_c40_56 t_Table2_c40_59

private theorem ok_Table2_c40_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a1c934041924401104188 10 t_Table2_c40_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9124248a4820a00820041924401104188)
    (m2 := 0x9124208a4820a00820041820001104188)
    (m3 := 0x9124208a4820a00820041820001100088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_56 ok_Table2_c40_59

private def t_Table2_c40_61 : NatCert :=
  .branch 35 t_Table2_c40_55 t_Table2_c40_60

private theorem ok_Table2_c40_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a1c934041924c01104188 10 t_Table2_c40_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9124248a4921a1c934041104001104188)
    (m2 := 0x9124248a4921814114041104001104108)
    (m3 := 0x912404084121814114041104001104108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_55 ok_Table2_c40_60

private def t_Table2_c40_62 : NatCert :=
  .branch 50 t_Table2_c40_54 t_Table2_c40_61

private theorem ok_Table2_c40_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a1c934045924c01104188 10 t_Table2_c40_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9124248a4921a1c830000820801104188)
    (m2 := 0x9124248a4821a1c830000820801000088)
    (m3 := 0x8124208a4821a1c830000820801000088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_54 ok_Table2_c40_61

private def t_Table2_c40_63 : NatCert :=
  .branch 19 t_Table2_c40_53 t_Table2_c40_62

private theorem ok_Table2_c40_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9124248a4921a1c934045924c01184188 10 t_Table2_c40_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9124248a4921a1c934045924401004100)
    (m2 := 0x9124248a4921a1c114045104401004100)
    (m3 := 0x912424084901a1c114045104401004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_53 ok_Table2_c40_62

private def t_Table2_c40_64 : NatCert :=
  .branch 125 t_Table2_c40_52 t_Table2_c40_63

private theorem ok_Table2_c40_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9324248a4921a1c934045924c01184188 10 t_Table2_c40_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1004040a4921a1c934045924c01184188)
    (m2 := 0x10040402410121c934045924c01184188)
    (m3 := 0x10040402410121c914045124c01184188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_52 ok_Table2_c40_63

private def t_Table2_c40_65 : NatCert :=
  .branch 59 t_Table2_c40_51 t_Table2_c40_64

private theorem ok_Table2_c40_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9324248a4921a1c934845924c01184188 10 t_Table2_c40_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9324248a4921a14114045104c01184188)
    (m2 := 0x932424884101814114045104c01104108)
    (m3 := 0x112424884101814114045104c01104108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_51 ok_Table2_c40_64

private def t_Table2_c40_66 : NatCert :=
  .branch 122 t_Table2_c40_46 t_Table2_c40_65

private theorem ok_Table2_c40_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9364248a4921a1c934845924c01184188 10 t_Table2_c40_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200208a4921a1c934845924c01184188)
    (m2 := 0x8200208a4821a0c934845924c01184188)
    (m3 := 0x8200208a4821a0c920841824801184188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_46 ok_Table2_c40_65

private def t_Table2_c40_67 : NatCert :=
  .branch 13 t_Table2_c40_45 t_Table2_c40_66

private theorem ok_Table2_c40_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9364248a4921a1c934845924c01186188 10 t_Table2_c40_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9364248a4921a1c934845924c01100100)
    (m2 := 0x9364248a4921a1c914045904401100100)
    (m3 := 0x93642488412121c114045904401100100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_45 ok_Table2_c40_66

private def t_Table2_c40_68 : NatCert :=
  .branch 104 t_Table2_c40_44 t_Table2_c40_67

private theorem ok_Table2_c40_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9364249a4921a1c934845924c01186188 10 t_Table2_c40_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932420820821a1c934845924c01186188)
    (m2 := 0x932420820821a08820845924c01186188)
    (m3 := 0x932420820821a08820845820801186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_44 ok_Table2_c40_67

private def t_Table2_c40_69 : NatCert :=
  .branch 119 t_Table2_c40_43 t_Table2_c40_68

private theorem ok_Table2_c40_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4921a1c934845924c01186188 10 t_Table2_c40_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x114004104921a1c934845924c01186188)
    (m2 := 0x11400410490121c934845924c01186188)
    (m3 := 0x11400410490121c934045104c01186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_43 ok_Table2_c40_68

private def t_Table2_c40_70 : NatCert :=
  .branch 94 t_Table2_c40_42 t_Table2_c40_69

private theorem ok_Table2_c40_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4d21a1c934845924c01186188 10 t_Table2_c40_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936c208a0020a0c934845924c01186188)
    (m2 := 0x922c208a0020a0c924804924c01186188)
    (m3 := 0x922c208a0020a0c924804924800186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_42 ok_Table2_c40_69

private def t_Table2_c40_71 : NatCert :=
  .branch 90 t_Table2_c40_37 t_Table2_c40_70

private theorem ok_Table2_c40_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4d61a1c934845924c01186188 10 t_Table2_c40_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936c249a4800a18934845924c01186188)
    (m2 := 0x9368249a4800a18830800820c01186188)
    (m3 := 0x9368249a4800a18830800820c00086088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_37 ok_Table2_c40_70

private def t_Table2_c40_72 : NatCert :=
  .branch 86 t_Table2_c40_34 t_Table2_c40_71

private theorem ok_Table2_c40_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4d65a1c934845924c01186188 10 t_Table2_c40_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936c248a0c20a08834845924c01186188)
    (m2 := 0x832c248a0c20a08824841824801186188)
    (m3 := 0x832c248a0c20a08824841824801082088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_34 ok_Table2_c40_71

private def t_Table2_c40_73 : NatCert :=
  .branch 32 t_Table2_c40_25 t_Table2_c40_72

private theorem ok_Table2_c40_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4d65a1c934845924d01186188 10 t_Table2_c40_73 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936c249a4d65a1c934840820801082188)
    (m2 := 0x936c249a4d64a18830800820801082188)
    (m3 := 0x936c208a0c24a18830800820801082188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_25 ok_Table2_c40_72

private def t_Table2_c40_74 : NatCert :=
  .branch 56 t_Table2_c40_24 t_Table2_c40_73

private theorem ok_Table2_c40_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936c249a4d65a1c934945924d01186188 10 t_Table2_c40_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936c249a4d65a18830801820d01186188)
    (m2 := 0x936c249a0c60a18830801820901082188)
    (m3 := 0x832c249a0c60a18830801820901082188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_24 ok_Table2_c40_73

private def t_Table2_c40_75 : NatCert :=
  .branch 116 t_Table2_c40_17 t_Table2_c40_74

private theorem ok_Table2_c40_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936d249a4d65a1c934945924d01186188 10 t_Table2_c40_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8328208a0d65a1c934945924d01186188)
    (m2 := 0x8328208a0961a08924945924d01186188)
    (m3 := 0x8328208a0961a08924841820901186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_17 ok_Table2_c40_74

private def t_Table2_c40_76 : NatCert :=
  .branch 80 t_Table2_c40_12 t_Table2_c40_75

private theorem ok_Table2_c40_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936d249a4d65b1c934945924d01186188 10 t_Table2_c40_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936d249a0c20808820945924d01186188)
    (m2 := 0x932c209a0c20808820941820901186188)
    (m3 := 0x932c209a0c20808820941820901082088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_12 ok_Table2_c40_75

private def t_Table2_c40_77 : NatCert :=
  .branch 120 t_Table2_c40_3 t_Table2_c40_76

private theorem ok_Table2_c40_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x937d249a4d65b1c934945924d01186188 10 t_Table2_c40_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200208a4d65b1c934945924d01186188)
    (m2 := 0x9200208a0c24a18834945924d01186188)
    (m3 := 0x9200208a0c24a18830900920c01186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_3 ok_Table2_c40_76

private def t_Table2_c40_78 : NatCert :=
  .branch 114 t_Table2_c40_2 t_Table2_c40_77

private theorem ok_Table2_c40_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x937d649a4d65b1c934945924d01186188 10 t_Table2_c40_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9268008a0d65b1c934945924d01186188)
    (m2 := 0x9268008a0c60b18830945924d01186188)
    (m3 := 0x9268008a0c60b18830804824c01186188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c40_2 ok_Table2_c40_77

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_40`. -/
theorem Table2_132_chunk_40 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x937d649a4d65b1c934945924d01186188 10 c = true :=
  ⟨t_Table2_c40_78, ok_Table2_c40_78⟩

private def t_Table2_c41_0 : NatCert :=
  (.leaf [0x3981637f04574b050904616b7713047c18024543440354363003, 0x11171d0b04513f7b2304])

private theorem ok_Table2_c41_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29880080a0092083882410008218a0a20 8 t_Table2_c41_0 = true := by
  decide

private def t_Table2_c41_1 : NatCert :=
  (.leaf [
    0x577f8163043f234b0504616b771304547c36180408264403307602,
    0x39111d034509430317510b7b04])

private theorem ok_Table2_c41_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x298c0080a0092083882410048218a0b20 9 t_Table2_c41_1 = true := by
  decide

private def t_Table2_c41_2 : NatCert :=
  .branch 116 t_Table2_c41_0 t_Table2_c41_1

private theorem ok_Table2_c41_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x298d0080a0092083882410048218a0b20 9 t_Table2_c41_2 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29880080a0092083882410048218a0b20)
    (m2 := 0x29880080a0092083882410048218a0b20)
    (m3 := 0x29880080a0092083882410008218a0b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_0 ok_Table2_c41_1

private def t_Table2_c41_3 : NatCert :=
  (.leaf [0x4b3f111704404a446e043654025e684c22044557510904727c7603, 0x5d0163397f03])

private theorem ok_Table2_c41_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9044410860921c318240000400820200 8 t_Table2_c41_3 = true := by
  decide

private def t_Table2_c41_4 : NatCert :=
  (.leaf [
    0x574b397f044561430904405e4c2204684a446e04727c365404777602,
    0x51177b0b0423053f5d046381111d04])

private theorem ok_Table2_c41_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x298c4410a60921c398240000c20820a20 9 t_Table2_c41_4 = true := by
  decide

private def t_Table2_c41_5 : NatCert :=
  .branch 107 t_Table2_c41_3 t_Table2_c41_4

private theorem ok_Table2_c41_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x298c4490a60921c398240000c20820a20 9 t_Table2_c41_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29044410860921c398240000c20820a20)
    (m2 := 0x9044410860921c318240000c20820a20)
    (m3 := 0x9044410860921c318240000400820a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_3 ok_Table2_c41_4

private def t_Table2_c41_6 : NatCert :=
  (.leaf [0x0e017a74220336187c03776b021d11024c7630030901137f02])

private theorem ok_Table2_c41_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94d008000000100000410004210a4200 8 t_Table2_c41_6 = true := by
  decide

private def t_Table2_c41_7 : NatCert :=
  (.leaf [
    0x5751637f047b816b7704611309032322025e187c36047a740e034c763003,
    0x11394b1d04170b3f0504])

private theorem ok_Table2_c41_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29cd0080a408218008241000c218a4a20 9 t_Table2_c41_7 = true := by
  decide

private def t_Table2_c41_8 : NatCert :=
  .branch 93 t_Table2_c41_6 t_Table2_c41_7

private theorem ok_Table2_c41_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29cd0080a608218008241000c218a4a20 9 t_Table2_c41_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29cd00800000010008241000c218a4a20)
    (m2 := 0x94d00800000010000041000c218a4a20)
    (m3 := 0x94d008000000100000410004210a4200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_6 ok_Table2_c41_7

private def t_Table2_c41_9 : NatCert :=
  (.leaf [0x57817f630411170b0504231d6b13044561094304224c405e045680381a04, 0x394b023f5d517b04])

private theorem ok_Table2_c41_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x38800080a60c218298300000c248a0a20 9 t_Table2_c41_9 = true := by
  decide

private def t_Table2_c41_10 : NatCert :=
  (.leaf [0x365a3032040e4a54037c76027a4022030809027f573903436b02])

private theorem ok_Table2_c41_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94400800049004090245000400004300 8 t_Table2_c41_10 = true := by
  decide

private def t_Table2_c41_11 : NatCert :=
  (.leaf [0x1801080e3203365a305404404a22037a7c760377136b03095102])

private theorem ok_Table2_c41_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14c00800041204010045000401084300 8 t_Table2_c41_11 = true := by
  decide

private def t_Table2_c41_12 : NatCert :=
  (.leaf [
    0x3f0b055d0423111d13046b7743031836540e044a4022037a7c7603,
    0x577f7b810445094b5104325a300804])

private theorem ok_Table2_c41_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29cc0080024920c298045000c210a4b20 9 t_Table2_c41_12 = true := by
  decide

private def t_Table2_c41_13 : NatCert :=
  .branch 57 t_Table2_c41_11 t_Table2_c41_12

private theorem ok_Table2_c41_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29cc0080024920c298245000c210a4b20 9 t_Table2_c41_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29cc00800249204010045000c210a4b20)
    (m2 := 0x29cc00800041204010045000401084300)
    (m3 := 0x14c00800041204010045000401084300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_11 ok_Table2_c41_12

private def t_Table2_c41_14 : NatCert :=
  .branch 23 t_Table2_c41_10 t_Table2_c41_13

private theorem ok_Table2_c41_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29cc0080024920c298245000c218a4b20 9 t_Table2_c41_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29cc0080024920c298245000400004300)
    (m2 := 0x29cc00800249204090245000400004300)
    (m3 := 0x29cc00800049004090245000400004300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_10 ok_Table2_c41_13

private def t_Table2_c41_15 : NatCert :=
  (.leaf [
    0x23175d0504776b130345610943047a684022046e32080374804c7604,
    0x393f0b7b046311811d0457514b7f04])

private theorem ok_Table2_c41_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x38cd0490a208218298204000c208a0b20 9 t_Table2_c41_15 = true := by
  decide

private def t_Table2_c41_16 : NatCert :=
  (.leaf [
    0x3f5d2305045763817f04091302616b774304263002204a7203085a361804,
    0x394b451104171d0b5104])

private theorem ok_Table2_c41_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x28084080a24820c2882410049218a0b20 9 t_Table2_c41_16 = true := by
  decide

private def t_Table2_c41_17 : NatCert :=
  (.leaf [
    0x395d2305046b7713034561094304225e1840044c8002505a322604,
    0x174b511d043f110b7b0457817f6304])

private theorem ok_Table2_c41_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x38880080a648318298204004c218a0a20 9 t_Table2_c41_17 = true := by
  decide

private def t_Table2_c41_18 : NatCert :=
  (.leaf [0x504a6e0e04364c5e300468201a3e0480767c0318170251090277136b03, 0x08325a26047440562204])

private theorem ok_Table2_c41_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110d04900444314014045004505884300 9 t_Table2_c41_18 = true := by
  decide

private def t_Table2_c41_19 : NatCert :=
  (.leaf [0x201a300357817f63043f5d4b0504236b1d130436187c034561094304, 0x175102110b777b045a3e02])

private theorem ok_Table2_c41_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x29880080a24820828c0410009258a0a20 9 t_Table2_c41_19 = true := by
  decide

private def t_Table2_c41_20 : NatCert :=
  (.leaf [
    0x5d510b63041a80380357094b05046b231d1304457f614304777602,
    0x265a08031711817b04320e2003])

private theorem ok_Table2_c41_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x388c0080a2482082801040049248a4b20 9 t_Table2_c41_20 = true := by
  decide

private def t_Table2_c41_21 : NatCert :=
  (.leaf [0x26085a300436320e3804224c185e0480767c03170b02776b13033f4302, 0x1a203e68044a506e03])

private theorem ok_Table2_c41_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110c0490044011408c145004505884900 9 t_Table2_c41_21 = true := by
  decide

private def t_Table2_c41_22 : NatCert :=
  (.leaf [0x3e3802224c5e0317111d13045d234b05046b77614304807c7603, 0x20013f510b7b04457f816304])

private theorem ok_Table2_c41_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0080a60021828c100000d208a0820 9 t_Table2_c41_22 = true := by
  decide

private def t_Table2_c41_23 : NatCert :=
  (.leaf [0x808102560e1a38042620686e045a7630032313027f614303365e187c04, 0x323e2250044a4c4b03])

private theorem ok_Table2_c41_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39040410244411c084145004d05084000 9 t_Table2_c41_23 = true := by
  decide

private def t_Table2_c41_24 : NatCert :=
  (.leaf [0x20681a3e044a500e6e04364c305e0480767c036b017f630261430903, 0x265a023222563804])

private theorem ok_Table2_c41_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19040490a444114084145004504004200 9 t_Table2_c41_24 = true := by
  decide

private def t_Table2_c41_25 : NatCert :=
  (.leaf [0x1123131d04616b7743040905025d5e02181a02807c760336303203, 0x813f7b035145637f04])

private theorem ok_Table2_c41_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0080a6002002880450008250a0220 9 t_Table2_c41_25 = true := by
  decide

private def t_Table2_c41_26 : NatCert :=
  (.leaf [
    0x517f7b03236b131d04560e1a38042620686e04365e18034561430904,
    0x223e325004811163033f5d4b0504])

private theorem ok_Table2_c41_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x28800490a60430828c144004d250a4220 9 t_Table2_c41_26 = true := by
  decide

private def t_Table2_c41_27 : NatCert :=
  (.leaf [
    0x2313111d041a3e803804564c682204616b4377044b050903365e187c04,
    0x326e0e5004517b3f5d048163457f0420265a3004])

private theorem ok_Table2_c41_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39880490a64431828c145004d250a4220 10 t_Table2_c41_27 = true := by
  decide

private def t_Table2_c41_28 : NatCert :=
  .branch 118 t_Table2_c41_26 t_Table2_c41_27

private theorem ok_Table2_c41_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64431828c145004d250a4220 10 t_Table2_c41_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x28800490a64431828c145004d250a4220)
    (m2 := 0x28800490a60430828c145004d250a4220)
    (m3 := 0x28800490a60430828c144004d250a4220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_26 ok_Table2_c41_27

private def t_Table2_c41_29 : NatCert :=
  .branch 74 t_Table2_c41_25 t_Table2_c41_28

private theorem ok_Table2_c41_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64431c28c145004d250a4220 10 t_Table2_c41_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490a600200288045004d250a4220)
    (m2 := 0x398c0080a6002002880450008250a4220)
    (m3 := 0x398c0080a6002002880450008250a0220) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_25 ok_Table2_c41_28

private def t_Table2_c41_30 : NatCert :=
  .branch 23 t_Table2_c41_24 t_Table2_c41_29

private theorem ok_Table2_c41_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64431c28c145004d258a4220 10 t_Table2_c41_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490a64431c28c145004504004200)
    (m2 := 0x398c0490a644314084145004504004200)
    (m3 := 0x398c0490a444114084145004504004200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_24 ok_Table2_c41_29

private def t_Table2_c41_31 : NatCert :=
  .branch 11 t_Table2_c41_23 t_Table2_c41_30

private theorem ok_Table2_c41_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64431c28c145004d258a4a20 10 t_Table2_c41_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490a64431c28c145004d05084000)
    (m2 := 0x398c0490a64431c284145004d05084000)
    (m3 := 0x398c0490244411c084145004d05084000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_23 ok_Table2_c41_30

private def t_Table2_c41_32 : NatCert :=
  .branch 8 t_Table2_c41_22 t_Table2_c41_31

private theorem ok_Table2_c41_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64431c28c145004d258a4b20 10 t_Table2_c41_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490a64431c28c145004d208a0820)
    (m2 := 0x398c0490a64431c28c100000d208a0820)
    (m3 := 0x398c0490a60021828c100000d208a0820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_22 ok_Table2_c41_31

private def t_Table2_c41_33 : NatCert :=
  .branch 87 t_Table2_c41_21 t_Table2_c41_32

private theorem ok_Table2_c41_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64c31c28c145004d258a4b20 10 t_Table2_c41_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490044011408c145004d258a4b20)
    (m2 := 0x110c0490044011408c1450045258a4b20)
    (m3 := 0x110c0490044011408c145004505884900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_21 ok_Table2_c41_32

private def t_Table2_c41_34 : NatCert :=
  .branch 64 t_Table2_c41_20 t_Table2_c41_33

private theorem ok_Table2_c41_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398c0490a64c31c29c145004d258a4b20 10 t_Table2_c41_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398c0490a64c208280104004d258a4b20)
    (m2 := 0x398c0080a2482082801040049248a4b20)
    (m3 := 0x388c0080a2482082801040049248a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_20 ok_Table2_c41_33

private def t_Table2_c41_35 : NatCert :=
  .branch 116 t_Table2_c41_19 t_Table2_c41_34

private theorem ok_Table2_c41_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398d0490a64c31c29c145004d258a4b20 10 t_Table2_c41_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x29880080a64c31c29c145004d258a4b20)
    (m2 := 0x29880080a24820828c145004d258a4b20)
    (m3 := 0x29880080a24820828c0410009258a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_19 ok_Table2_c41_34

private def t_Table2_c41_36 : NatCert :=
  .branch 57 t_Table2_c41_18 t_Table2_c41_35

private theorem ok_Table2_c41_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398d0490a64c31c29c345004d258a4b20 10 t_Table2_c41_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x398d0490a64c314014045004d258a4b20)
    (m2 := 0x398d04900444314014045004505884300)
    (m3 := 0x110d04900444314014045004505884300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_18 ok_Table2_c41_35

private def t_Table2_c41_37 : NatCert :=
  .branch 114 t_Table2_c41_17 t_Table2_c41_36

private theorem ok_Table2_c41_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x398d4490a64c31c29c345004d258a4b20 10 t_Table2_c41_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x38880080a64c31c29c345004d258a4b20)
    (m2 := 0x38880080a648318298345004d258a4b20)
    (m3 := 0x38880080a648318298204004c218a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_17 ok_Table2_c41_36

private def t_Table2_c41_38 : NatCert :=
  .branch 122 t_Table2_c41_16 t_Table2_c41_37

private theorem ok_Table2_c41_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39cd4490a64c31c29c345004d258a4b20 10 t_Table2_c41_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x28084080a64c31c29c345004d258a4b20)
    (m2 := 0x28084080a24820c29c345004d258a4b20)
    (m3 := 0x28084080a24820c2882410049258a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_16 ok_Table2_c41_37

private def t_Table2_c41_39 : NatCert :=
  .branch 84 t_Table2_c41_15 t_Table2_c41_38

private theorem ok_Table2_c41_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39cd4490a64d31c29c345004d258a4b20 10 t_Table2_c41_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x39cd4490a20821829c345004d258a4b20)
    (m2 := 0x38cd0490a208218298204000c258a4b20)
    (m3 := 0x38cd0490a208218298204000c208a0b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_15 ok_Table2_c41_38

private def t_Table2_c41_40 : NatCert :=
  .branch 98 t_Table2_c41_14 t_Table2_c41_39

private theorem ok_Table2_c41_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39cd4490e64d31c29c345004d258a4b20 10 t_Table2_c41_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x39cc0080024921c29c345004d258a4b20)
    (m2 := 0x29cc0080024920c298245004d258a4b20)
    (m3 := 0x29cc0080024920c298245000c218a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_14 ok_Table2_c41_39

private def t_Table2_c41_41 : NatCert :=
  .branch 120 t_Table2_c41_9 t_Table2_c41_40

private theorem ok_Table2_c41_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39dd4490e64d31c29c345004d258a4b20 10 t_Table2_c41_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x38800080e64d31c29c345004d258a4b20)
    (m2 := 0x38800080a60c21829c345004d258a4b20)
    (m3 := 0x38800080a60c218298300000c258a4b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_9 ok_Table2_c41_40

private def t_Table2_c41_42 : NatCert :=
  .branch 68 t_Table2_c41_8 t_Table2_c41_41

private theorem ok_Table2_c41_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39dd4490e64d31c39c345004d258a4b20 10 t_Table2_c41_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x39dd4490e648218008241004d258a4b20)
    (m2 := 0x39cd0080a608218008241000c218a4b20)
    (m3 := 0x29cd0080a608218008241000c218a4a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_8 ok_Table2_c41_41

private def t_Table2_c41_43 : NatCert :=
  .branch 20 t_Table2_c41_5 t_Table2_c41_42

private theorem ok_Table2_c41_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39dd4490e64d31c39c345004d259a4b20 10 t_Table2_c41_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x39dd4490e64d31c39c345000c20820a20)
    (m2 := 0x39dd4490e64d31c398240000c20820a20)
    (m3 := 0x39dd4490a60921c398240000c20820a20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_5 ok_Table2_c41_42

private def t_Table2_c41_44 : NatCert :=
  .branch 92 t_Table2_c41_2 t_Table2_c41_43

private theorem ok_Table2_c41_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39dd4490e74d31c39c345004d259a4b20 10 t_Table2_c41_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x39dd4080a00920839c345004d259a4b20)
    (m2 := 0x298d0080a009208388241004d259a4b20)
    (m3 := 0x298d0080a0092083882410048218a0b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c41_2 ok_Table2_c41_43

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_41`. -/
theorem Table2_132_chunk_41 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x39dd4490e74d31c39c345004d259a4b20 10 c = true :=
  ⟨t_Table2_c41_44, ok_Table2_c41_44⟩

end ForbiddenDifferences
