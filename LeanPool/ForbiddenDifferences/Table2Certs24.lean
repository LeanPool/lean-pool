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
# Branch-and-Bound Certificates for Table2 (Part 24)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c55_0 : NatCert :=
  (.leaf [0x4f7d8379044c405e1804070d170b045008027c76022703027a743803, 0x6b43025f496503])

private theorem ok_Table2_c55_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x836500820c00192090100008001802988 9 t_Table2_c55_0 = true := by
  decide

private def t_Table2_c55_1 : NatCert :=
  (.leaf [0x076b0b030d491f03047c36180321277903723076031a8038035e6802, 0x7d4302175f658304])

private theorem ok_Table2_c55_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932440920c00002080141008285802888 9 t_Table2_c55_1 = true := by
  decide

private def t_Table2_c55_2 : NatCert :=
  (.leaf [0x4f7d837904490d1f0304224a4c032117270b04746e32035e407c03765a02, 0x65015f07436b04])

private theorem ok_Table2_c55_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832504820c40096090004008680802888 9 t_Table2_c55_2 = true := by
  decide

private def t_Table2_c55_3 : NatCert :=
  (.leaf [0x38323e14040d1765034f7d837904076b0b0349211f0304807602, 0x274302440826034a2c720e04])

private theorem ok_Table2_c55_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92244082000008618410410c280906988 9 t_Table2_c55_3 = true := by
  decide

private def t_Table2_c55_4 : NatCert :=
  (.leaf [0x4f4327034a0149211f030408263003076b0b035a5436180444726203, 0x0d65025f177d8304])

private theorem ok_Table2_c55_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x82004082484108618004100c281802988 9 t_Table2_c55_4 = true := by
  decide

private def t_Table2_c55_5 : NatCert :=
  (.leaf [0x5f7d4303076b0b034f212779040d1f03037c180236320230760280146203, 0x17836503])

private theorem ok_Table2_c55_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932400824800080080045008281902888 9 t_Table2_c55_5 = true := by
  decide

private def t_Table2_c55_6 : NatCert :=
  (.leaf [0x076b0b034f7d8379047c400249211f03044c807603180e025c723e03, 0x0d1765035f4302])

private theorem ok_Table2_c55_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932440820900092094000000281806888 9 t_Table2_c55_6 = true := by
  decide

private def t_Table2_c55_7 : NatCert :=
  (.leaf [0x0d491f03044f7d8379041721270b04224c4003185a0214328003, 0x65015f07436b04])

private theorem ok_Table2_c55_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922000820840092090004008681902888 9 t_Table2_c55_7 = true := by
  decide

private def t_Table2_c55_8 : NatCert :=
  (.leaf [0x0d491f0304076b0b034f21277904187c02434402543630035a3e5c03, 0x7d015f17836504])

private theorem ok_Table2_c55_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832000820941082184041008281802888 9 t_Table2_c55_8 = true := by
  decide

private def t_Table2_c55_9 : NatCert :=
  (.leaf [0x0d491f0304076b0b034f2127790440016862027c1854034c7602, 0x7d43025f17658304])

private theorem ok_Table2_c55_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832400924801092090000008281802888 9 t_Table2_c55_9 = true := by
  decide

private def t_Table2_c55_10 : NatCert :=
  (.leaf [0x171802076b0b030d491f03044f21277904364c30037c7602080e6e03, 0x6583025f7d4303])

private theorem ok_Table2_c55_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832404820800092080041008281806988 9 t_Table2_c55_10 = true := by
  decide

private def t_Table2_c55_11 : NatCert :=
  (.leaf [0x0d491f0304076b0b034f212779041718025436302c040844027c7602, 0x7d43025f658303])

private theorem ok_Table2_c55_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832400820801082180041108281802988 9 t_Table2_c55_11 = true := by
  decide

private def t_Table2_c55_12 : NatCert :=
  (.leaf [0x0d491f0304076b0b034f21277904446e02682202621402807602, 0x7d43025f17836504])

private theorem ok_Table2_c55_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922404924800082180000008680902888 9 t_Table2_c55_12 = true := by
  decide

private def t_Table2_c55_13 : NatCert :=
  (.leaf [
    0x44686e6204184c402204070d170b04272103034f7d837904807c7603,
    0x14085a3004491f43032c54380e045f6b6503])

private theorem ok_Table2_c55_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932404924841092190101108681906988 10 t_Table2_c55_13 = true := by
  decide

private def t_Table2_c55_14 : NatCert :=
  .branch 54 t_Table2_c55_12 t_Table2_c55_13

private theorem ok_Table2_c55_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932404924841092190141108681906988 10 t_Table2_c55_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932404924841092180000008681906988)
    (m2 := 0x932404924800082180000008680902888)
    (m3 := 0x922404924800082180000008680902888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_12 ok_Table2_c55_13

private def t_Table2_c55_15 : NatCert :=
  .branch 92 t_Table2_c55_11 t_Table2_c55_14

private theorem ok_Table2_c55_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932404924941092190141108681906988 10 t_Table2_c55_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932400820801082190141108681906988)
    (m2 := 0x832400820801082180041108681906988)
    (m3 := 0x832400820801082180041108281802988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_11 ok_Table2_c55_14

private def t_Table2_c55_16 : NatCert :=
  .branch 62 t_Table2_c55_10 t_Table2_c55_15

private theorem ok_Table2_c55_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932404924941092194141108681906988 10 t_Table2_c55_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932404924941092080041008681906988)
    (m2 := 0x932404820800092080041008281806988)
    (m3 := 0x832404820800092080041008281806988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_10 ok_Table2_c55_15

private def t_Table2_c55_17 : NatCert :=
  .branch 50 t_Table2_c55_9 t_Table2_c55_16

private theorem ok_Table2_c55_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932404924941092194145108681906988 10 t_Table2_c55_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932404924941092090000008281906988)
    (m2 := 0x932404924801092090000008281802888)
    (m3 := 0x832400924801092090000008281802888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_9 ok_Table2_c55_16

private def t_Table2_c55_18 : NatCert :=
  .branch 116 t_Table2_c55_8 t_Table2_c55_17

private theorem ok_Table2_c55_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932504924941092194145108681906988 10 t_Table2_c55_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x832000820941092194145108681906988)
    (m2 := 0x832000820941082184145108681906988)
    (m3 := 0x832000820941082184041008281906988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_8 ok_Table2_c55_17

private def t_Table2_c55_19 : NatCert :=
  .branch 114 t_Table2_c55_7 t_Table2_c55_18

private theorem ok_Table2_c55_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932544924941092194145108681906988 10 t_Table2_c55_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x922000820941092194145108681906988)
    (m2 := 0x922000820840092090145108681906988)
    (m3 := 0x922000820840092090004008681906988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_7 ok_Table2_c55_18

private def t_Table2_c55_20 : NatCert :=
  .branch 38 t_Table2_c55_6 t_Table2_c55_19

private theorem ok_Table2_c55_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93254492494109219414510c681906988 10 t_Table2_c55_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932544924941092194000000281806988)
    (m2 := 0x932544924900092094000000281806888)
    (m3 := 0x932440820900092094000000281806888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_6 ok_Table2_c55_19

private def t_Table2_c55_21 : NatCert :=
  .branch 74 t_Table2_c55_5 t_Table2_c55_20

private theorem ok_Table2_c55_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93254492494109619414510c681906988 10 t_Table2_c55_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93254492480008008004510c681906988)
    (m2 := 0x932400824800080080045008281906988)
    (m3 := 0x932400824800080080045008281902888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_5 ok_Table2_c55_20

private def t_Table2_c55_22 : NatCert :=
  .branch 122 t_Table2_c55_4 t_Table2_c55_21

private theorem ok_Table2_c55_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93654492494109619414510c681906988 10 t_Table2_c55_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x82004082494109619414510c681906988)
    (m2 := 0x82004082484108619414510c681906988)
    (m3 := 0x82004082484108618004100c281906988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_4 ok_Table2_c55_21

private def t_Table2_c55_23 : NatCert :=
  .branch 94 t_Table2_c55_3 t_Table2_c55_22

private theorem ok_Table2_c55_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d4109619414510c681906988 10 t_Table2_c55_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93654082000008619414510c681906988)
    (m2 := 0x92244082000008618410410c681906988)
    (m3 := 0x92244082000008618410410c280906988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_3 ok_Table2_c55_22

private def t_Table2_c55_24 : NatCert :=
  .branch 26 t_Table2_c55_2 t_Table2_c55_23

private theorem ok_Table2_c55_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d4109619414510c685906988 10 t_Table2_c55_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544924d41096194145008680802888)
    (m2 := 0x936544924d41096090004008680802888)
    (m3 := 0x936504820c40096090004008680802888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_2 ok_Table2_c55_23

private def t_Table2_c55_25 : NatCert :=
  .branch 80 t_Table2_c55_1 t_Table2_c55_24

private theorem ok_Table2_c55_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d4119619414510c685906988 10 t_Table2_c55_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544920c0000208014510c685906988)
    (m2 := 0x932440920c00002080141008285906988)
    (m3 := 0x932440920c00002080141008285802888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_1 ok_Table2_c55_24

private def t_Table2_c55_26 : NatCert :=
  .branch 32 t_Table2_c55_0 t_Table2_c55_25

private theorem ok_Table2_c55_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d4119619414510c785906988 10 t_Table2_c55_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544924d41196194140008001802988)
    (m2 := 0x936544924d40192090100008001802988)
    (m3 := 0x936500820c00192090100008001802988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c55_0 ok_Table2_c55_25

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_55`. -/
theorem Table2_132_chunk_55 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d4119619414510c785906988 10 c = true :=
  ⟨t_Table2_c55_26, ok_Table2_c55_26⟩

private def t_Table2_c56_0 : NatCert :=
  (.leaf [0x404c5e180474500856047d8379034165476b047a7c76030d07090304, 0x5f0117515303])

private theorem ok_Table2_c56_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x836500820c04b10830000000001802388 9 t_Table2_c56_0 = true := by
  decide

private def t_Table2_c56_1 : NatCert :=
  (.leaf [0x4165476b04171802365e30037d8379031f0321037c768003721a6803, 0x5f53020d090703])

private theorem ok_Table2_c56_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932440920c00800820041000285802288 9 t_Table2_c56_1 = true := by
  decide

private def t_Table2_c56_2 : NatCert :=
  (.leaf [0x6583470351097903415f076b041f0321035e367c1804307602266e023e01, 0x0d177d5304])

private theorem ok_Table2_c56_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832404820c00a00824041004281802288 9 t_Table2_c56_2 = true := by
  decide

private def t_Table2_c56_3 : NatCert :=
  (.leaf [0x51097903415f076b04187c02363002545a44031f0321031a3e5c03, 0x0d17537d0465834703])

private theorem ok_Table2_c56_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832000820941a00924041000285802288 9 t_Table2_c56_3 = true := by
  decide

private def t_Table2_c56_4 : NatCert :=
  (.leaf [0x4022025179025e4c5c62044165476b043e54027a807c76041f210303, 0x530d027d175f8304])

private theorem ok_Table2_c56_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936400824d01a10834000000680802008 9 t_Table2_c56_4 = true := by
  decide

private def t_Table2_c56_5 : NatCert :=
  (.leaf [0x5f7d6b033001264a024117515304545a361804447262031f032103, 0x0d09070365478303])

private theorem ok_Table2_c56_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x820040824841a04920041004281802288 9 t_Table2_c56_5 = true := by
  decide

private def t_Table2_c56_6 : NatCert :=
  (.leaf [0x65834703415f076b04510979037c1802362c021f03210354264403307602, 0x0d17537d04])

private theorem ok_Table2_c56_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832400820801a00920041104281802288 9 t_Table2_c56_6 = true := by
  decide

private def t_Table2_c56_7 : NatCert :=
  (.leaf [0x62686e033214027d79830303510903415f076b04804c7603172102, 0x22400265471f0d04])

private theorem ok_Table2_c56_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922404924800210830004000680902288 9 t_Table2_c56_7 = true := by
  decide

private def t_Table2_c56_8 : NatCert :=
  (.leaf [0x415f076b04517909031f032103446e02684a22033e621403807602, 0x0d5365470417837d03])

private theorem ok_Table2_c56_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922404924800a04924000000680902288 9 t_Table2_c56_8 = true := by
  decide

private def t_Table2_c56_9 : NatCert :=
  (.leaf [0x415f076b04517909031f0321035e224c03302c02180e14037c7602, 0x0d177d530465478303])

private theorem ok_Table2_c56_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x832400820c00a10820001100681906288 9 t_Table2_c56_9 = true := by
  decide

private def t_Table2_c56_10 : NatCert :=
  (.leaf [0x415f076b04517909031718025a30021f03210314320e037c807603, 0x0d7d530365478303])

private theorem ok_Table2_c56_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932400820840a00820005000281906288 9 t_Table2_c56_10 = true := by
  decide

private def t_Table2_c56_11 : NatCert :=
  (.leaf [0x1a3e146204724a6e0e04224c5e180480767c03211f0303097902, 0x2c0132265a3004])

private theorem ok_Table2_c56_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x112444004440014004005104685104208 9 t_Table2_c56_11 = true := by
  decide

private def t_Table2_c56_12 : NatCert :=
  (.leaf [0x1f65478304030951035f076b037c5e1840047921026214024c807603, 0x0d177d5304])

private theorem ok_Table2_c56_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932400824c00a10810000000281902288 9 t_Table2_c56_12 = true := by
  decide

private def t_Table2_c56_13 : NatCert :=
  (.leaf [0x3e8032037d0d53036547830351790903723076035f076b031f032103, 0x62016e264a03])

private theorem ok_Table2_c56_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x922444824800a04804005004280002288 9 t_Table2_c56_13 = true := by
  decide

private def t_Table2_c56_14 : NatCert :=
  (.leaf [
    0x177d0d53044a6e720e0465478303517909037c8076035f076b031f032103,
    0x3e1a1462045e4c224004305a322604])

private theorem ok_Table2_c56_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444824c40a14814005004684906288 10 t_Table2_c56_14 = true := by
  decide

private def t_Table2_c56_15 : NatCert :=
  .branch 24 t_Table2_c56_13 t_Table2_c56_14

private theorem ok_Table2_c56_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444824c40a14814005004685906288 10 t_Table2_c56_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444824c40a14814005004280002288)
    (m2 := 0x932444824c40a04804005004280002288)
    (m3 := 0x932444824800a04804005004280002288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_13 ok_Table2_c56_14

private def t_Table2_c56_16 : NatCert :=
  .branch 44 t_Table2_c56_12 t_Table2_c56_15

private theorem ok_Table2_c56_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444824c40a14814005104685906288 10 t_Table2_c56_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444824c40a14810000000281906288)
    (m2 := 0x932444824c00a10810000000281902288)
    (m3 := 0x932400824c00a10810000000281902288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_12 ok_Table2_c56_15

private def t_Table2_c56_17 : NatCert :=
  .branch 65 t_Table2_c56_11 t_Table2_c56_16

private theorem ok_Table2_c56_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444824c40a14834005104685906288 10 t_Table2_c56_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444824c40014004005104685906288)
    (m2 := 0x932444004440014004005104685104288)
    (m3 := 0x112444004440014004005104685104208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_11 ok_Table2_c56_16

private def t_Table2_c56_18 : NatCert :=
  .branch 104 t_Table2_c56_10 t_Table2_c56_17

private theorem ok_Table2_c56_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444924c40a14834005104685906288 10 t_Table2_c56_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932400820840a14834005104685906288)
    (m2 := 0x932400820840a00820005104685906288)
    (m3 := 0x932400820840a00820005000281906288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_10 ok_Table2_c56_17

private def t_Table2_c56_19 : NatCert :=
  .branch 68 t_Table2_c56_9 t_Table2_c56_18

private theorem ok_Table2_c56_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444924c40a14934005104685906288 10 t_Table2_c56_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444924c40a10820001104685906288)
    (m2 := 0x932400820c00a10820001100681906288)
    (m3 := 0x832400820c00a10820001100681906288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_9 ok_Table2_c56_18

private def t_Table2_c56_20 : NatCert :=
  .branch 54 t_Table2_c56_8 t_Table2_c56_19

private theorem ok_Table2_c56_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444924c40a14934045104685906288 10 t_Table2_c56_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444924c40a14924000000685906288)
    (m2 := 0x932444924800a04924000000680902288)
    (m3 := 0x922404924800a04924000000680902288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_8 ok_Table2_c56_19

private def t_Table2_c56_21 : NatCert :=
  .branch 84 t_Table2_c56_7 t_Table2_c56_20

private theorem ok_Table2_c56_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444924c41a14934045104685906288 10 t_Table2_c56_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932444924800210834045104685906288)
    (m2 := 0x922404924800210830004000685906288)
    (m3 := 0x922404924800210830004000680902288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_7 ok_Table2_c56_20

private def t_Table2_c56_22 : NatCert :=
  .branch 92 t_Table2_c56_6 t_Table2_c56_21

private theorem ok_Table2_c56_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x932444924d41a14934045104685906288 10 t_Table2_c56_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x932440820801a00934045104685906288)
    (m2 := 0x832400820801a00920041104685906288)
    (m3 := 0x832400820801a00920041104281802288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_6 ok_Table2_c56_21

private def t_Table2_c56_23 : NatCert :=
  .branch 122 t_Table2_c56_5 t_Table2_c56_22

private theorem ok_Table2_c56_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936444924d41a14934045104685906288 10 t_Table2_c56_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x820040824d41a14934045104685906288)
    (m2 := 0x820040824841a04934045104685906288)
    (m3 := 0x820040824841a04920041004285906288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_5 ok_Table2_c56_22

private def t_Table2_c56_24 : NatCert :=
  .branch 8 t_Table2_c56_4 t_Table2_c56_23

private theorem ok_Table2_c56_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936444924d41a14934045104685906388 10 t_Table2_c56_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936444924d41a14934045104680802008)
    (m2 := 0x936444924d41a14934000000680802008)
    (m3 := 0x936444924d01a10834000000680802008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_4 ok_Table2_c56_23

private def t_Table2_c56_25 : NatCert :=
  .branch 116 t_Table2_c56_3 t_Table2_c56_24

private theorem ok_Table2_c56_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d41a14934045104685906388 10 t_Table2_c56_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x832000820d41a14934045104685906388)
    (m2 := 0x832000820941a00924045104685906388)
    (m3 := 0x832000820941a00924041000285906388) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_3 ok_Table2_c56_24

private def t_Table2_c56_26 : NatCert :=
  .branch 86 t_Table2_c56_2 t_Table2_c56_25

private theorem ok_Table2_c56_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d45a14934045104685906388 10 t_Table2_c56_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544820c00a00834045104685906388)
    (m2 := 0x832404820c00a00824041004285906388)
    (m3 := 0x832404820c00a00824041004281802288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_2 ok_Table2_c56_25

private def t_Table2_c56_27 : NatCert :=
  .branch 80 t_Table2_c56_1 t_Table2_c56_26

private theorem ok_Table2_c56_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d45b14934045104685906388 10 t_Table2_c56_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544920c00800820045104685906388)
    (m2 := 0x932440920c00800820041000285906388)
    (m3 := 0x932440920c00800820041000285802288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_1 ok_Table2_c56_26

private def t_Table2_c56_28 : NatCert :=
  .branch 32 t_Table2_c56_0 t_Table2_c56_27

private theorem ok_Table2_c56_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d45b14934045104785906388 10 t_Table2_c56_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x936544924d45b14934040000001802388)
    (m2 := 0x936544924d44b10830000000001802388)
    (m3 := 0x936500820c04b10830000000001802388) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c56_0 ok_Table2_c56_27

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_56`. -/
theorem Table2_132_chunk_56 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x936544924d45b14934045104785906388 10 c = true :=
  ⟨t_Table2_c56_28, ok_Table2_c56_28⟩

private def t_Table2_c57_0 : NatCert :=
  (.leaf [0x83655f03070d7303491f4303112105035a083618042044266204, 0x300172544a037d812f6b04])

private theorem ok_Table2_c57_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa200c08248410061800418043810221a0 9 t_Table2_c57_0 = true := by
  decide

private def t_Table2_c57_1 : NatCert :=
  (.leaf [0x6321675d042d7f2743042f816b0320447262045a36081804058302, 0x6101300126544a03])

private theorem ok_Table2_c57_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa8004088e241004180041a0c301000120 9 t_Table2_c57_1 = true := by
  decide

private def t_Table2_c57_2 : NatCert :=
  (.leaf [0x544a44260483410205232d034f6b7d03203672300443091f0f04171802, 0x074902085a02])

private theorem ok_Table2_c57_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200408000410861a00412049818083a0 9 t_Table2_c57_2 = true := by
  decide

private def t_Table2_c57_3 : NatCert :=
  (.leaf [0x210f1103542630032d277f0317535d035a083618041f833b032072446204, 0x494a0273030903])

private theorem ok_Table2_c57_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8800c000424180610084120c381828308 9 t_Table2_c57_3 = true := by
  decide

private def t_Table2_c57_4 : NatCert :=
  (.leaf [0x4a01263002615d0f0321272d03817f837d042044726204545a361804, 0x1f012953654704])

private theorem ok_Table2_c57_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa004002624180490004122c381008000 9 t_Table2_c57_4 = true := by
  decide

private def t_Table2_c57_5 : NatCert :=
  (.leaf [0x050b025d5f4103272d025a08361804734f0217117d810472446203, 0x4a0126543003])

private theorem ok_Table2_c57_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2200c0004a4108412004120c001820920 9 t_Table2_c57_5 = true := by
  decide

private def t_Table2_c57_6 : NatCert :=
  (.leaf [0x5a5436036703026d094f0373610f7f04442620620443494703302f02, 0x72084a03])

private theorem ok_Table2_c57_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800c2086041086980041804100008308 9 t_Table2_c57_6 = true := by
  decide

private def t_Table2_c57_7 : NatCert :=
  (.leaf [0x43617f036d49670304836541037244206204545a361804475d2903, 0x73094f034a0108263003])

private theorem ok_Table2_c57_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8800c20a62410869a0041024101000308 9 t_Table2_c57_7 = true := by
  decide

private def t_Table2_c57_8 : NatCert :=
  (.leaf [0x494f0226083003437d7f0327092d03045a54361804442072620483653b03, 0x4a01])

private theorem ok_Table2_c57_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a004002404108618084120c101000308 9 t_Table2_c57_8 = true := by
  decide

private def t_Table2_c57_9 : NatCert :=
  (.leaf [0x26300803090b022072446204052341032f29813b04365a54180427617f03])

private theorem ok_Table2_c57_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x28004000604100012084182c901000b20 9 t_Table2_c57_9 = true := by
  decide

private def t_Table2_c57_10 : NatCert :=
  (.leaf [0x26544a0323018165833b0405292f0b0421037303365a08180420726203, 0x3001])

private theorem ok_Table2_c57_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa000c0024041004000841824b01000928 9 t_Table2_c57_10 = true := by
  decide

private def t_Table2_c57_11 : NatCert :=
  (.leaf [0x265430037f270220724462044f5f0261736d67045a360818047d3b8103, 0x4a01])

private theorem ok_Table2_c57_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2a00c208684108410084100c101000100 9 t_Table2_c57_11 = true := by
  decide

private def t_Table2_c57_12 : NatCert :=
  (.leaf [
    0x65413b5f04837d817f042f300254264a032072446204085a361804,
    0x2d21272304096d614f04730f0367042947530b04])

private theorem ok_Table2_c57_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6841884920841a2cb01008b08 10 t_Table2_c57_12 = true := by
  decide

private def t_Table2_c57_13 : NatCert :=
  .branch 5 t_Table2_c57_11 t_Table2_c57_12

private theorem ok_Table2_c57_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6841884920841a2cb01008b28 10 t_Table2_c57_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6841884920841a2cb01000100)
    (m2 := 0xaa00c20a684188492084100c101000100)
    (m3 := 0xaa00c20a684108410084100c101000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_11 ok_Table2_c57_12

private def t_Table2_c57_14 : NatCert :=
  .branch 67 t_Table2_c57_10 t_Table2_c57_13

private theorem ok_Table2_c57_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a68418849a0841a2cb01008b28 10 t_Table2_c57_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6841004000841a2cb01008b28)
    (m2 := 0xaa00c0024041004000841824b01000b28)
    (m3 := 0xa000c0024041004000841824b01000928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_10 ok_Table2_c57_13

private def t_Table2_c57_15 : NatCert :=
  .branch 73 t_Table2_c57_9 t_Table2_c57_14

private theorem ok_Table2_c57_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a68418869a0841a2cb01008b28 10 t_Table2_c57_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6841000120841a2cb01008b28)
    (m2 := 0xa8004000604100012084182c901008b28)
    (m3 := 0x28004000604100012084182c901000b20) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_9 ok_Table2_c57_14

private def t_Table2_c57_16 : NatCert :=
  .branch 93 t_Table2_c57_8 t_Table2_c57_15

private theorem ok_Table2_c57_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6a418869a0841a2cb01008b28 10 t_Table2_c57_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c00240410869a0841a2cb01008b28)
    (m2 := 0x8a004002404108618084120cb01008b28)
    (m3 := 0x8a004002404108618084120c101000308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_8 ok_Table2_c57_15

private def t_Table2_c57_17 : NatCert :=
  .branch 17 t_Table2_c57_7 t_Table2_c57_16

private theorem ok_Table2_c57_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6a418869a0841a2cb01028b28 10 t_Table2_c57_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6a418869a0841a2c101000308)
    (m2 := 0xaa00c20a6a418869a0041024101000308)
    (m3 := 0xaa00c20a62410869a0041024101000308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_7 ok_Table2_c57_16

private def t_Table2_c57_18 : NatCert :=
  .branch 23 t_Table2_c57_6 t_Table2_c57_17

private theorem ok_Table2_c57_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6a418869a0841a2cb01828b28 10 t_Table2_c57_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6a418869a0841a04100008308)
    (m2 := 0xaa00c20a6a41886980041804100008308)
    (m3 := 0xaa00c2086041086980041804100008308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_6 ok_Table2_c57_17

private def t_Table2_c57_19 : NatCert :=
  .branch 31 t_Table2_c57_5 t_Table2_c57_18

private theorem ok_Table2_c57_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6a418869a0841a2cb81828b28 10 t_Table2_c57_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6a418869a084120c001820b28)
    (m2 := 0xaa00c20a6a4108412004120c001820920)
    (m3 := 0xaa00c0004a4108412004120c001820920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_5 ok_Table2_c57_18

private def t_Table2_c57_20 : NatCert :=
  .branch 7 t_Table2_c57_4 t_Table2_c57_19

private theorem ok_Table2_c57_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c20a6a418869a0841a2cb81828ba8 10 t_Table2_c57_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c20a6a418869a0841a2cb81008000)
    (m2 := 0xaa00c20a6a418869a004122c381008000)
    (m3 := 0xaa00c20a624180490004122c381008000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_4 ok_Table2_c57_19

private def t_Table2_c57_21 : NatCert :=
  .branch 107 t_Table2_c57_3 t_Table2_c57_20

private theorem ok_Table2_c57_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c28a6a418869a0841a2cb81828ba8 10 t_Table2_c57_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa800c00042418869a0841a2cb81828ba8)
    (m2 := 0x8800c0004241806100841a2cb81828ba8)
    (m3 := 0x8800c000424180610084120c381828ba8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_3 ok_Table2_c57_20

private def t_Table2_c57_22 : NatCert :=
  .branch 99 t_Table2_c57_2 t_Table2_c57_21

private theorem ok_Table2_c57_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c28aea418869a0841a2cb81828ba8 10 t_Table2_c57_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00408000410869a0841a2cb81828ba8)
    (m2 := 0x8200408000410861a004122cb81828ba8)
    (m3 := 0x8200408000410861a00412049818083a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_2 ok_Table2_c57_21

private def t_Table2_c57_23 : NatCert :=
  .branch 13 t_Table2_c57_1 t_Table2_c57_22

private theorem ok_Table2_c57_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c28aea418869a0841a2cb8182aba8 10 t_Table2_c57_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c28aea418869a0841a2cb01000120)
    (m2 := 0xaa00c28aea41886980041a0c301000120)
    (m3 := 0xaa00c288e241004180041a0c301000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_1 ok_Table2_c57_22

private def t_Table2_c57_24 : NatCert :=
  .branch 81 t_Table2_c57_0 t_Table2_c57_23

private theorem ok_Table2_c57_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c28aea41a869a0841a2cb8182aba8 10 t_Table2_c57_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaa00c28a4841006180841a2cb8182aba8)
    (m2 := 0xa200c082484100618004180438182aba8)
    (m3 := 0xa200c08248410061800418043810221a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c57_0 ok_Table2_c57_23

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_57`. -/
theorem Table2_132_chunk_57 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaa00c28aea41a869a0841a2cb8182aba8 10 c = true :=
  ⟨t_Table2_c57_24, ok_Table2_c57_24⟩

private def t_Table2_c58_0 : NatCert :=
  (.leaf [0x73796d670440504c030b052f03294781030818027c760274563803, 0x09030f03512d277f04])

private theorem ok_Table2_c58_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292582080004310810100a28001008b28 9 t_Table2_c58_0 = true := by
  decide

private def t_Table2_c58_1 : NatCert :=
  (.leaf [0x512d0f0305090307045008022963476504405e1803563802744c7603, 0x0b5d02232702])

private theorem ok_Table2_c58_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x500028604310810100228801008ba8 9 t_Table2_c58_1 = true := by
  decide

private def t_Table2_c58_2 : NatCert :=
  (.leaf [0x637927037f612d0f0447816583045150024c405e18047c760274563803, 0x7b5d295304])

private theorem ok_Table2_c58_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a50002a604b10810100228001008000 9 t_Table2_c58_2 = true := by
  decide

private def t_Table2_c58_3 : NatCert :=
  (.leaf [0x4c405e036b016583810305112f03730d021808027c760249430274563803])

private theorem ok_Table2_c58_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10580820404012090100800001022120 9 t_Table2_c58_3 = true := by
  decide

private def t_Table2_c58_4 : NatCert :=
  (.leaf [0x090f0d03237b6b0341178305044f5002404c5e031808027c760274563803, 0x2d494303])

private theorem ok_Table2_c58_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8185008004041920b010020080180a320 9 t_Table2_c58_4 = true := by
  decide

private def t_Table2_c58_5 : NatCert :=
  (.leaf [0x0f67490304736d7f79044c40185e04500802530b027c760274563803, 0x094f436104])

private theorem ok_Table2_c58_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92582082404992090100000001008b08 8 t_Table2_c58_5 = true := by
  decide

private def t_Table2_c58_6 : NatCert :=
  (.leaf [0x730f7f79044c40185e04500802038102530b027c760274563803, 0x4f0961036d43674904])

private theorem ok_Table2_c58_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292582082404992090100000001008b08 9 t_Table2_c58_6 = true := by
  decide

private def t_Table2_c58_7 : NatCert :=
  .branch 59 t_Table2_c58_5 t_Table2_c58_6

private theorem ok_Table2_c58_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292582082404992090900000001008b08 9 t_Table2_c58_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x292582082404992090100000001008b08)
    (m2 := 0x292582082404992090100000001008b08)
    (m3 := 0x92582082404992090100000001008b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_5 ok_Table2_c58_6

private def t_Table2_c58_8 : NatCert :=
  (.leaf [0x504c40032d490303837f020d3b11030818024f656b037c760274563803, 0x09432703])

private theorem ok_Table2_c58_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x890500820004192090900208001022308 9 t_Table2_c58_8 = true := by
  decide

private def t_Table2_c58_9 : NatCert :=
  (.leaf [0x4c405e1804817b025008027f436127046783026b052f037c760274563803, 0x2d01])

private theorem ok_Table2_c58_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa98500882404110090100a08001000120 9 t_Table2_c58_9 = true := by
  decide

private def t_Table2_c58_10 : NatCert :=
  (.leaf [0x5001404c5e0365813b03180802834f6d790447530b037c760274563803, 0x6b4102])

private theorem ok_Table2_c58_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12502820404990830900000001000900 9 t_Table2_c58_10 = true := by
  decide

private def t_Table2_c58_11 : NatCert :=
  (.leaf [0x3b414703404c5e037b817f031808027c76020f03670374563803, 0x172902050b112f04])

private theorem ok_Table2_c58_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x298500080404010830900820001828928 9 t_Table2_c58_11 = true := by
  decide

private def t_Table2_c58_12 : NatCert :=
  (.leaf [0x7367034904094361270408500283050240185e035638022f3b02744c7603, 0x6d01])

private theorem ok_Table2_c58_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800582082404112090900808001000328 9 t_Table2_c58_12 = true := by
  decide

private def t_Table2_c58_13 : NatCert :=
  (.leaf [0x7361024c405e18047f7927035008026d436749047c760274563803813b02])

private theorem ok_Table2_c58_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x292582082404112090900008001000100 9 t_Table2_c58_13 = true := by
  decide

private def t_Table2_c58_14 : NatCert :=
  (.leaf [0x404c5e180427436103296b020b2f531104090f03037c760274563803, 0x085002])

private theorem ok_Table2_c58_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10500802404910090100828001028b08 9 t_Table2_c58_14 = true := by
  decide

private def t_Table2_c58_15 : NatCert :=
  (.leaf [
    0x812f113b046d674903040f737f7904404c185e045008027c760274563803,
    0x6b0b29470443270961046553174104])

private theorem ok_Table2_c58_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2925828a24049128b0900828001828b08 10 t_Table2_c58_15 = true := by
  decide

private def t_Table2_c58_16 : NatCert :=
  .branch 131 t_Table2_c58_14 t_Table2_c58_15

private theorem ok_Table2_c58_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa925828a24049128b0900828001828b08 10 t_Table2_c58_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x105028a24049128b0900828001828b08)
    (m2 := 0x105008024049128b0900828001828b08)
    (m3 := 0x10500802404910090100828001828b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_14 ok_Table2_c58_15

private def t_Table2_c58_17 : NatCert :=
  .branch 5 t_Table2_c58_13 t_Table2_c58_16

private theorem ok_Table2_c58_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa925828a24049128b0900828001828b28 10 t_Table2_c58_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa925828a24049128b0900828001000100)
    (m2 := 0xa925828a24049128b0900008001000100)
    (m3 := 0xa925828a2404112090900008001000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_13 ok_Table2_c58_16

private def t_Table2_c58_18 : NatCert :=
  .branch 123 t_Table2_c58_12 t_Table2_c58_17

private theorem ok_Table2_c58_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a24049128b0900828001828b28 10 t_Table2_c58_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8005820a24049128b0900828001828b28)
    (m2 := 0x8005820824041120b0900828001828b28)
    (m3 := 0x800582082404112090900808001828b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_12 ok_Table2_c58_17

private def t_Table2_c58_19 : NatCert :=
  .branch 79 t_Table2_c58_11 t_Table2_c58_18

private theorem ok_Table2_c58_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a24049928b0900828001828b28 10 t_Table2_c58_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828a0404010830900828001828b28)
    (m2 := 0x298500080404010830900820001828b28)
    (m3 := 0x298500080404010830900820001828928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_11 ok_Table2_c58_18

private def t_Table2_c58_20 : NatCert :=
  .branch 45 t_Table2_c58_10 t_Table2_c58_19

private theorem ok_Table2_c58_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a24049928b0900a28001828b28 10 t_Table2_c58_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828a24049928b0900000001828b28)
    (m2 := 0xa9a5828a0404990830900000001000900)
    (m3 := 0xa12502820404990830900000001000900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_10 ok_Table2_c58_19

private def t_Table2_c58_21 : NatCert :=
  .branch 13 t_Table2_c58_9 t_Table2_c58_20

private theorem ok_Table2_c58_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a24049928b0900a2800182ab28 10 t_Table2_c58_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828a24049928b0900a28001000120)
    (m2 := 0xa9a5828a2404992890100a08001000120)
    (m3 := 0xa9a582882404110090100a08001000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_9 ok_Table2_c58_20

private def t_Table2_c58_22 : NatCert :=
  .branch 93 t_Table2_c58_8 t_Table2_c58_21

private theorem ok_Table2_c58_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a26049928b0900a2800182ab28 10 t_Table2_c58_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5808200041928b0900a2800182ab28)
    (m2 := 0x89050082000419209090020800182ab28)
    (m3 := 0x890500820004192090900208001022308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_8 ok_Table2_c58_21

private def t_Table2_c58_23 : NatCert :=
  .branch 35 t_Table2_c58_7 t_Table2_c58_22

private theorem ok_Table2_c58_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828a26049928b0900a2880182ab28 10 t_Table2_c58_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828a26049928b090000000100ab28)
    (m2 := 0xa9a5828a2604992090900000001008b08)
    (m3 := 0xa92582082404992090900000001008b08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_7 ok_Table2_c58_22

private def t_Table2_c58_24 : NatCert :=
  .branch 99 t_Table2_c58_4 t_Table2_c58_23

private theorem ok_Table2_c58_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828aa6049928b0900a2880182ab28 10 t_Table2_c58_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5008004041928b0900a2880182ab28)
    (m2 := 0x8185008004041920b010022880182ab28)
    (m3 := 0x8185008004041920b010020080180a328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_4 ok_Table2_c58_23

private def t_Table2_c58_25 : NatCert :=
  .branch 81 t_Table2_c58_3 t_Table2_c58_24

private theorem ok_Table2_c58_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828aa604b928b0900a2880182ab28 10 t_Table2_c58_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828a0404012090900a2880182ab28)
    (m2 := 0xa1058082040401209010080000182ab28)
    (m3 := 0xa10580820404012090100800001022120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_3 ok_Table2_c58_24

private def t_Table2_c58_26 : NatCert :=
  .branch 7 t_Table2_c58_2 t_Table2_c58_25

private theorem ok_Table2_c58_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a5828aa604b928b0900a2880182aba8 10 t_Table2_c58_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a5828aa604b928b0900a28801008000)
    (m2 := 0xa9a5828aa604b928b0100228001008000)
    (m3 := 0xa9a5828aa604b10810100228001008000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_2 ok_Table2_c58_25

private def t_Table2_c58_27 : NatCert :=
  .branch 125 t_Table2_c58_1 t_Table2_c58_26

private theorem ok_Table2_c58_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaba5828aa604b928b0900a2880182aba8 10 t_Table2_c58_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5000aa604b928b0900a2880182aba8)
    (m2 := 0x5000286043108b0900a2880182aba8)
    (m3 := 0x50002860431081010022880182aba8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_1 ok_Table2_c58_26

private def t_Table2_c58_28 : NatCert :=
  .branch 95 t_Table2_c58_0 t_Table2_c58_27

private theorem ok_Table2_c58_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaba5828aae04b928b0900a2880182aba8 10 t_Table2_c58_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaba5820800043128b0900a2880182aba8)
    (m2 := 0x292582080004310810100a2880182aba8)
    (m3 := 0x292582080004310810100a28001008b28) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c58_0 ok_Table2_c58_27

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_58`. -/
theorem Table2_132_chunk_58 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xaba5828aae04b928b0900a2880182aba8 10 c = true :=
  ⟨t_Table2_c58_28, ok_Table2_c58_28⟩

private def t_Table2_c59_0 : NatCert :=
  (.leaf [0x212d0f035150022614325a0429471f6504225e18400405030907044c8002, 0x2327020b5d6303])

private theorem ok_Table2_c59_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000002864031081000422ce81108aa8 9 t_Table2_c59_0 = true := by
  decide

private def t_Table2_c59_1 : NatCert :=
  (.leaf [0x0f670349044f50027f8002530b02184c5e4004145a32260463813b03, 0x4361026d097903])

private theorem ok_Table2_c59_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x38200208a440992090804004001108a08 9 t_Table2_c59_1 = true := by
  decide

private def t_Table2_c59_2 : NatCert :=
  (.leaf [0x670f4903046d094f790463470250265a0332148003224c5e40046b2f02, 0x1f43617f04])

private theorem ok_Table2_c59_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18200288a440192890004804480108208 9 t_Table2_c59_2 = true := by
  decide

private def t_Table2_c59_3 : NatCert :=
  (.leaf [0x4f070d030f09052d04491f83032218405e04325a142604416b7b034c8002, 0x43015001])

private theorem ok_Table2_c59_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9080008004401920b000420448110a2a0 9 t_Table2_c59_3 = true := by
  decide

private def t_Table2_c59_4 : NatCert :=
  (.leaf [0x8129534704413b072f042240025026321404185a5e034c80024f6d2703, 0x6b01655f8303])

private theorem ok_Table2_c59_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb00002820c4099083080482c401100080 9 t_Table2_c59_4 = true := by
  decide

private def t_Table2_c59_5 : NatCert :=
  (.leaf [0x05210265818303110d025f076b430422185e4004145a3226044c8002, 0x49011f2f02])

private theorem ok_Table2_c59_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb00000820c400120900048046811220a0 9 t_Table2_c59_5 = true := by
  decide

private def t_Table2_c59_6 : NatCert :=
  (.leaf [0x50265a037f6143270432148003185e4c40045d2f02816b7b03058302, 0x22012d216703])

private theorem ok_Table2_c59_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb88000882640110090004a0c601100020 9 t_Table2_c59_6 = true := by
  decide

private def t_Table2_c59_7 : NatCert :=
  (.leaf [0x0b016b075f41047b5d810311052d03274f79032632145a04])

private theorem ok_Table2_c59_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20a000800a4008002000420c0001208a0 8 t_Table2_c59_7 = true := by
  decide

private def t_Table2_c59_8 : NatCert :=
  (.leaf [
    0x6b43676104055d0b2104272d09030481112f3b046d83797f042632145a04,
    0x532902075f4f4904657b474104])

private theorem ok_Table2_c59_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa8a0028a2a408828a0804a2c200120aa8 9 t_Table2_c59_8 = true := by
  decide

private def t_Table2_c59_9 : NatCert :=
  .branch 31 t_Table2_c59_7 t_Table2_c59_8

private theorem ok_Table2_c59_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa8a0028a2a408828a0804a2c280120aa8 9 t_Table2_c59_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa8a0028a2a408828a080420c000120aa8)
    (m2 := 0xa8a0028a2a4008002000420c0001208a0)
    (m3 := 0xa8a000800a4008002000420c0001208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_7 ok_Table2_c59_8

private def t_Table2_c59_10 : NatCert :=
  (.leaf [0x7b5d5f41046b0b07050426325a14045e224018044f790211272d03818002, 0x5001])

private theorem ok_Table2_c59_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30a000800e4018003000420c4011208a0 9 t_Table2_c59_10 = true := by
  decide

private def t_Table2_c59_11 : NatCert :=
  (.leaf [0x2650325a04110121490222185e4004272d0309045d5302148002833b02, 0x7f7902])

private theorem ok_Table2_c59_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x98200000064090201080420c601120208 9 t_Table2_c59_11 = true := by
  decide

private def t_Table2_c59_12 : NatCert :=
  (.leaf [0x110b2f038129653b045a502603837902225e1840040521030332148003, 0x5d7b02])

private theorem ok_Table2_c59_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb0a000020640100010804824601120828 9 t_Table2_c59_12 = true := by
  decide

private def t_Table2_c59_13 : NatCert :=
  (.leaf [
    0x81292f3b04272d096104836d797f04505a2603225e40180414328003,
    0x65535f4f0405070b11045d7b4741042149670304])

private theorem ok_Table2_c59_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0020a2e40982830804a2c601120aa8 10 t_Table2_c59_13 = true := by
  decide

private def t_Table2_c59_14 : NatCert :=
  .branch 67 t_Table2_c59_12 t_Table2_c59_13

private theorem ok_Table2_c59_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0020a2e409828b0804a2c601120aa8 10 t_Table2_c59_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0020a2e40100010804a2c601120aa8)
    (m2 := 0xb8a000020640100010804824601120aa8)
    (m3 := 0xb0a000020640100010804824601120828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_12 ok_Table2_c59_13

private def t_Table2_c59_15 : NatCert :=
  .branch 107 t_Table2_c59_11 t_Table2_c59_14

private theorem ok_Table2_c59_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e409828b0804a2c601120aa8 10 t_Table2_c59_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb820000006409828b0804a2c601120aa8)
    (m2 := 0x982000000640902010804a2c601120aa8)
    (m3 := 0x98200000064090201080420c601120aa8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_11 ok_Table2_c59_14

private def t_Table2_c59_16 : NatCert :=
  .branch 31 t_Table2_c59_10 t_Table2_c59_15

private theorem ok_Table2_c59_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e409828b0804a2c681120aa8 10 t_Table2_c59_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028a2e409828b080420c401120aa8)
    (m2 := 0xb8a0028a2e4018003000420c4011208a0)
    (m3 := 0xb8a000800e4018003000420c4011208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_10 ok_Table2_c59_15

private def t_Table2_c59_17 : NatCert :=
  .branch 76 t_Table2_c59_9 t_Table2_c59_16

private theorem ok_Table2_c59_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e409928b0804a2c681120aa8 10 t_Table2_c59_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028a2a408828a0804a2c681120aa8)
    (m2 := 0xa8a0028a2a408828a0804a2c280120aa8)
    (m3 := 0xa8a0028a2a408828a0804a2c280120aa8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_9 ok_Table2_c59_16

private def t_Table2_c59_18 : NatCert :=
  .branch 13 t_Table2_c59_6 t_Table2_c59_17

private theorem ok_Table2_c59_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e409928b0804a2c681122aa8 10 t_Table2_c59_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028a2e409928b0804a2c601100020)
    (m2 := 0xb8a0028a2e40992890004a0c601100020)
    (m3 := 0xb8a002882640110090004a0c601100020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_6 ok_Table2_c59_17

private def t_Table2_c59_19 : NatCert :=
  .branch 81 t_Table2_c59_5 t_Table2_c59_18

private theorem ok_Table2_c59_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e40b928b0804a2c681122aa8 10 t_Table2_c59_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028a0c40012090804a2c681122aa8)
    (m2 := 0xb00000820c40012090004804681122aa8)
    (m3 := 0xb00000820c400120900048046811220a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_5 ok_Table2_c59_18

private def t_Table2_c59_20 : NatCert :=
  .branch 15 t_Table2_c59_4 t_Table2_c59_19

private theorem ok_Table2_c59_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028a2e40b928b0804a2c68112aaa8 10 t_Table2_c59_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028a2e40b928b0804a2c401100080)
    (m2 := 0xb8a0028a2e40b9283080482c401100080)
    (m3 := 0xb8a002820c4099083080482c401100080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_4 ok_Table2_c59_19

private def t_Table2_c59_21 : NatCert :=
  .branch 99 t_Table2_c59_3 t_Table2_c59_20

private theorem ok_Table2_c59_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028aae40b928b0804a2c68112aaa8 10 t_Table2_c59_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0008004401928b0804a2c68112aaa8)
    (m2 := 0x9080008004401920b000422c68112aaa8)
    (m3 := 0x9080008004401920b000420448110a2a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_3 ok_Table2_c59_20

private def t_Table2_c59_22 : NatCert :=
  .branch 23 t_Table2_c59_2 t_Table2_c59_21

private theorem ok_Table2_c59_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028aae40b928b0804a2c68192aaa8 10 t_Table2_c59_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028aae40b928b0804a04480108208)
    (m2 := 0xb8a0028aae40b92890004804480108208)
    (m3 := 0xb8a00288a440192890004804480108208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_2 ok_Table2_c59_21

private def t_Table2_c59_23 : NatCert :=
  .branch 35 t_Table2_c59_1 t_Table2_c59_22

private theorem ok_Table2_c59_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8a0028aae40b928b0804a2ce8192aaa8 10 t_Table2_c59_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8a0028aae40b928b080400400110aaa8)
    (m2 := 0xb8a0028aae40992090804004001108a08)
    (m3 := 0xb8200208a440992090804004001108a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_1 ok_Table2_c59_22

private def t_Table2_c59_24 : NatCert :=
  .branch 125 t_Table2_c59_0 t_Table2_c59_23

private theorem ok_Table2_c59_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbaa0028aae40b928b0804a2ce8192aaa8 10 t_Table2_c59_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1000000aae40b928b0804a2ce8192aaa8)
    (m2 := 0x1000000286403108b0804a2ce8192aaa8)
    (m3 := 0x10000002864031081000422ce8192aaa8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c59_0 ok_Table2_c59_23

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_59`. -/
theorem Table2_132_chunk_59 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbaa0028aae40b928b0804a2ce8192aaa8 10 c = true :=
  ⟨t_Table2_c59_24, ok_Table2_c59_24⟩

end ForbiddenDifferences
