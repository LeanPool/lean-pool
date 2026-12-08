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
# Branch-and-Bound Certificates for Table2 (Part 23)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c51_0 : NatCert :=
  (.leaf [0x11231705040f19610371677d4904818002224c5e400456381a2c04, 0x39015d53577b0429510b6304])

private theorem ok_Table2_c51_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32802008a60ca12010300120c06828820 9 t_Table2_c51_0 = true := by
  decide

private def t_Table2_c51_1 : NatCert :=
  (.leaf [0x1117052304670f1961047c1802717d53490454362c0308264403747602, 0x7b29510b043957638104])

private theorem ok_Table2_c51_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23852008a009a02100240124803828920 9 t_Table2_c51_1 = true := by
  decide

private def t_Table2_c51_2 : NatCert :=
  (.leaf [
    0x6844403e042062266e044c5e361804222302390f6761047a807c7604,
    0x4a742c72045014085a041a380e5604])

private theorem ok_Table2_c51_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114544186444114114340104d0510c100 9 t_Table2_c51_2 = true := by
  decide

private def t_Table2_c51_3 : NatCert :=
  (.leaf [0x112305170457516361044c220271677d490450744a6e045e407c035a7602, 0x5d0f0b03397b298104])

private theorem ok_Table2_c51_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23852408a648316010200020c00828820 9 t_Table2_c51_3 = true := by
  decide

private def t_Table2_c51_4 : NatCert :=
  (.leaf [0x57610f5104171123050471677d1904621402185e36037c807a7604, 0x5d7b0b032939638104])

private theorem ok_Table2_c51_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c42008e608200000240020803928820 9 t_Table2_c51_4 = true := by
  decide

private def t_Table2_c51_5 : NatCert :=
  (.leaf [0x29172319045d5163610471677d490418365e03266e02203e027c7602, 0x0b0f05037b39118104])

private theorem ok_Table2_c51_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23842408a600202004240024903828820 9 t_Table2_c51_5 = true := by
  decide

private def t_Table2_c51_6 : NatCert :=
  (.leaf [0x5d290b63040f61190371677d49045e1802363802722068037c807603, 0x397b5781041117052304])

private theorem ok_Table2_c51_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33846018a608002000340020903828820 9 t_Table2_c51_6 = true := by
  decide

private def t_Table2_c51_7 : NatCert :=
  (.leaf [0x291723050457118163040f6119035418367c0471677d49045a20443e04, 0x39017b5d510b04])

private theorem ok_Table2_c51_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23802008a249202104240020903828820 9 t_Table2_c51_7 = true := by
  decide

private def t_Table2_c51_8 : NatCert :=
  (.leaf [0x57118163040f6119035e7c4003185a080371677d4904686e20034c7602, 0x5d7b510b042917230504])

private theorem ok_Table2_c51_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23842418a648212010000020903828920 9 t_Table2_c51_8 = true := by
  decide

private def t_Table2_c51_9 : NatCert :=
  (.leaf [0x1117230504290b5163040f6119030e365403185a1403717d49037c807603, 0x7b015d39578104])

private theorem ok_Table2_c51_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33842000a24920200024002080392c820 9 t_Table2_c51_9 = true := by
  decide

private def t_Table2_c51_10 : NatCert :=
  (.leaf [0x17110b05040f611903185e2240047a4c8003677d4903145a2603, 0x39015d7b5123045729638104])

private theorem ok_Table2_c51_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32c00008a648212010200024c03928820 9 t_Table2_c51_10 = true := by
  decide

private def t_Table2_c51_11 : NatCert :=
  (.leaf [0x36547c03402202203e1462047a804c760418190211017d714903, 0x265a44032c6e080e04])

private theorem ok_Table2_c51_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x134424004041012114040104503124100 9 t_Table2_c51_11 = true := by
  decide

private def t_Table2_c51_12 : NatCert :=
  (.leaf [0x29170b05040f196103115763810471677d49047c405e037a4c7603180802, 0x39017b512303])

private theorem ok_Table2_c51_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x23c42008a408212010200020803828920 9 t_Table2_c51_12 = true := by
  decide

private def t_Table2_c51_13 : NatCert :=
  (.leaf [0x110f0b0504292317190471677d49046e44026214023e2202807a7603, 0x7b3981035761516304])

private theorem ok_Table2_c51_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x32c42408e008202104200020c02928820 9 t_Table2_c51_13 = true := by
  decide

private def t_Table2_c51_14 : NatCert :=
  (.leaf [
    0x11170b05045e4c40220426626e440418080e140471677d4904807a7c7604,
    0x5a3e2c5404297b23510457396381040f611903])

private theorem ok_Table2_c51_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c42408e449212114200124c0392c920 10 t_Table2_c51_14 = true := by
  decide

private def t_Table2_c51_15 : NatCert :=
  .branch 54 t_Table2_c51_13 t_Table2_c51_14

private theorem ok_Table2_c51_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c42408e449212114240124c0392c920 10 t_Table2_c51_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c42408e449212104200020c0392c920)
    (m2 := 0x33c42408e008202104200020c02928820)
    (m3 := 0x32c42408e008202104200020c02928820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_13 ok_Table2_c51_14

private def t_Table2_c51_16 : NatCert :=
  .branch 32 t_Table2_c51_12 t_Table2_c51_15

private theorem ok_Table2_c51_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c42408e449212114240124d0392c920 10 t_Table2_c51_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c42408e449212114240020803828920)
    (m2 := 0x33c42408e448212010200020803828920)
    (m3 := 0x33c42008a408212010200020803828920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_12 ok_Table2_c51_15

private def t_Table2_c51_17 : NatCert :=
  .branch 93 t_Table2_c51_11 t_Table2_c51_16

private theorem ok_Table2_c51_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c42408e649212114240124d0392c920 10 t_Table2_c51_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c424004041012114240124d0392c920)
    (m2 := 0x134424004041012114040104d0392c920)
    (m3 := 0x134424004041012114040104503124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_11 ok_Table2_c51_16

private def t_Table2_c51_18 : NatCert :=
  .branch 114 t_Table2_c51_10 t_Table2_c51_17

private theorem ok_Table2_c51_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c46408e649212114240124d0392c920 10 t_Table2_c51_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32c00008a649212114240124d0392c920)
    (m2 := 0x32c00008a648212010240124d0392c920)
    (m3 := 0x32c00008a648212010200024c0392c920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_10 ok_Table2_c51_17

private def t_Table2_c51_19 : NatCert :=
  .branch 104 t_Table2_c51_9 t_Table2_c51_18

private theorem ok_Table2_c51_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c46418e649212114240124d0392c920 10 t_Table2_c51_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33842000a249212114240124d0392c920)
    (m2 := 0x33842000a249202000240124d0392c920)
    (m3 := 0x33842000a24920200024002080392c920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_9 ok_Table2_c51_18

private def t_Table2_c51_20 : NatCert :=
  .branch 56 t_Table2_c51_8 t_Table2_c51_19

private theorem ok_Table2_c51_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c46418e649212114340124d0392c920 10 t_Table2_c51_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c46418e649212010000020d0392c920)
    (m2 := 0x33c46418a648212010000020903828920)
    (m3 := 0x23842418a648212010000020903828920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_8 ok_Table2_c51_19

private def t_Table2_c51_21 : NatCert :=
  .branch 116 t_Table2_c51_7 t_Table2_c51_20

private theorem ok_Table2_c51_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e649212114340124d0392c920 10 t_Table2_c51_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x23802008a649212114340124d0392c920)
    (m2 := 0x23802008a249202104340124d0392c920)
    (m3 := 0x23802008a24920210424002090392c920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_7 ok_Table2_c51_20

private def t_Table2_c51_22 : NatCert :=
  .branch 80 t_Table2_c51_6 t_Table2_c51_21

private theorem ok_Table2_c51_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e649312114340124d0392c920 10 t_Table2_c51_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c56418a608002000340124d0392c920)
    (m2 := 0x33846018a60800200034002090392c920)
    (m3 := 0x33846018a608002000340020903828820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_6 ok_Table2_c51_21

private def t_Table2_c51_23 : NatCert :=
  .branch 86 t_Table2_c51_5 t_Table2_c51_22

private theorem ok_Table2_c51_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e64d312114340124d0392c920 10 t_Table2_c51_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c56408a600202014340124d0392c920)
    (m2 := 0x23842408a60020200424002490392c920)
    (m3 := 0x23842408a600202004240024903828820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_5 ok_Table2_c51_22

private def t_Table2_c51_24 : NatCert :=
  .branch 74 t_Table2_c51_4 t_Table2_c51_23

private theorem ok_Table2_c51_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e64d316114340124d0392c920 10 t_Table2_c51_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c56418e608200000240124d0392c920)
    (m2 := 0x33c42008e60820000024002080392c920)
    (m3 := 0x33c42008e608200000240020803928820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_4 ok_Table2_c51_23

private def t_Table2_c51_25 : NatCert :=
  .branch 26 t_Table2_c51_3 t_Table2_c51_24

private theorem ok_Table2_c51_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e64d316114340124d0792c920 10 t_Table2_c51_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c56418e64d316114340020c00828820)
    (m2 := 0x33c56418e64d316010200020c00828820)
    (m3 := 0x33c52408a648316010200020c00828820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_3 ok_Table2_c51_24

private def t_Table2_c51_26 : NatCert :=
  .branch 83 t_Table2_c51_2 t_Table2_c51_25

private theorem ok_Table2_c51_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e64db16114340124d0792c920 10 t_Table2_c51_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c564186444114114340124d0792c920)
    (m2 := 0x114544186444114114340104d0792c920)
    (m3 := 0x114544186444114114340104d0510c100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_2 ok_Table2_c51_25

private def t_Table2_c51_27 : NatCert :=
  .branch 92 t_Table2_c51_1 t_Table2_c51_26

private theorem ok_Table2_c51_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33c56418e74db16114340124d0792c920 10 t_Table2_c51_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x33c56008a009a02114340124d0792c920)
    (m2 := 0x23852008a009a02100240124d0792c920)
    (m3 := 0x23852008a009a02100240124803828920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_1 ok_Table2_c51_26

private def t_Table2_c51_28 : NatCert :=
  .branch 120 t_Table2_c51_0 t_Table2_c51_27

private theorem ok_Table2_c51_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d56418e74db16114340124d0792c920 10 t_Table2_c51_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x32802008e74db16114340124d0792c920)
    (m2 := 0x32802008a60ca12014340124d0792c920)
    (m3 := 0x32802008a60ca12010300120c0792c920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c51_0 ok_Table2_c51_27

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_51`. -/
theorem Table2_132_chunk_51 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x33d56418e74db16114340124d0792c920 10 c = true :=
  ⟨t_Table2_c51_28, ok_Table2_c51_28⟩

private def t_Table2_c52_0 : NatCert :=
  (.leaf [0x2d0f210304173b41037f80025127094f04224c405e0456382c1a04, 0x57395d6304])

private theorem ok_Table2_c52_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18000000860c290030b00308604808208 9 t_Table2_c52_0 = true := by
  decide

private def t_Table2_c52_1 : NatCert :=
  (.leaf [0x0f2d030904171802365e3003393802573b41031a206803807c7603, 0x5d210263277f7904])

private theorem ok_Table2_c52_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x192400108608000020b41208305808208 9 t_Table2_c52_1 = true := by
  decide

private def t_Table2_c52_2 : NatCert :=
  (.leaf [0x0f2d2103045e4c4018045117413b042779094f04544a0268621a037c7602, 0x5d016357397f04])

private theorem ok_Table2_c52_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9240010c609294030a00208205808208 9 t_Table2_c52_2 = true := by
  decide

private def t_Table2_c52_3 : NatCert :=
  (.leaf [0x5e367c180463397f030f212d030430760251173b41042779094f04, 0x5d013e0120266e03])

private theorem ok_Table2_c52_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92404008600280024a4120c301808208 9 t_Table2_c52_3 = true := by
  decide

private def t_Table2_c52_4 : NatCert :=
  (.leaf [0x5e404c036303025117413b042709794f047c76021808027a743803, 0x395d02572d0f7f04])

private theorem ok_Table2_c52_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x96500008608290030b00208001808308 9 t_Table2_c52_4 = true := by
  decide

private def t_Table2_c52_5 : NatCert :=
  (.leaf [0x2d390f7f044a0127214f030830025a5436180451173b410426446203, 0x57635d03090302])

private theorem ok_Table2_c52_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8000000c249284120a4120c201808308 9 t_Table2_c52_5 = true := by
  decide

private def t_Table2_c52_6 : NatCert :=
  (.leaf [0x4c5e0263210303173b41035179094f04180e02405c3e03807c7603, 0x5d0f02572d7f3904])

private theorem ok_Table2_c52_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x192400008708290034a0020020180c208 9 t_Table2_c52_6 = true := by
  decide

private def t_Table2_c52_7 : NatCert :=
  (.leaf [0x0f2d2103042779094f0451173b410444015a3e5c031a30025436187c04, 0x5d015763397f04])

private theorem ok_Table2_c52_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92000008349280124a41208205808208 9 t_Table2_c52_7 = true := by
  decide

private def t_Table2_c52_8 : NatCert :=
  (.leaf [0x0f7f79036321030327394f0318010836302c0451173b41045444027c7602, 0x2d095703])

private theorem ok_Table2_c52_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92400008009280120a41308201808308 9 t_Table2_c52_8 = true := by
  decide

private def t_Table2_c52_9 : NatCert :=
  (.leaf [0x216303035117413b042779094f04224c024a6e025e407c03765a02, 0x5d0f022d57397f04])

private theorem ok_Table2_c52_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92404008648294030a00208600808208 9 t_Table2_c52_9 = true := by
  decide

private def t_Table2_c52_10 : NatCert :=
  (.leaf [0x4a44680340364c30042c086e0e043e621403807c7603383902222102, 0x5e545a1804])

private theorem ok_Table2_c52_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110404104441014114341100601104100 9 t_Table2_c52_10 = true := by
  decide

private def t_Table2_c52_11 : NatCert :=
  (.leaf [0x6303022d2c02383e4a44040e0814032721794f04173b4103807602, 0x0901390f7f5704])

private theorem ok_Table2_c52_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x182400008008084124b0030820090c308 9 t_Table2_c52_11 = true := by
  decide

private def t_Table2_c52_12 : NatCert :=
  (.leaf [0x2721794f040f090303624c02173b4103181402404402807c7603, 0x5d016339577f04])

private theorem ok_Table2_c52_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240000c208090130a00008201908208 9 t_Table2_c52_12 = true := by
  decide

private def t_Table2_c52_13 : NatCert :=
  (.leaf [0x6339575d04210f2d03042779094f04173b4103801462037c183603307602, 0x7f01])

private theorem ok_Table2_c52_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240000c208080020a41208201908208 9 t_Table2_c52_13 = true := by
  decide

private def t_Table2_c52_14 : NatCert :=
  (.leaf [0x3e624403212d0303173b4103404c6822042779094f04305a0280767c03, 0x7f016357395d04])

private theorem ok_Table2_c52_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240010c248090134a01208600800208 9 t_Table2_c52_14 = true := by
  decide

private def t_Table2_c52_15 : NatCert :=
  (.leaf [
    0x40184c22046808446e040f212d030417413b032779094f04807c7603,
    0x38623e14045a303654045d016339577f04])

private theorem ok_Table2_c52_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c249090134b41208601908308 10 t_Table2_c52_15 = true := by
  decide

private def t_Table2_c52_16 : NatCert :=
  .branch 14 t_Table2_c52_14 t_Table2_c52_15

private theorem ok_Table2_c52_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c249090134b4120860190c308 10 t_Table2_c52_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19240410c249090134b41208600800208)
    (m2 := 0x19240410c249090134a01208600800208)
    (m3 := 0x19240410c248090134a01208600800208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_14 ok_Table2_c52_15

private def t_Table2_c52_17 : NatCert :=
  .branch 74 t_Table2_c52_13 t_Table2_c52_16

private theorem ok_Table2_c52_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c249094134b4120860190c308 10 t_Table2_c52_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19240410c208080020a4120860190c308)
    (m2 := 0x19240000c208080020a4120820190c308)
    (m3 := 0x19240000c208080020a41208201908208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_13 ok_Table2_c52_16

private def t_Table2_c52_18 : NatCert :=
  .branch 44 t_Table2_c52_12 t_Table2_c52_17

private theorem ok_Table2_c52_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c249094134b4130860190c308 10 t_Table2_c52_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19240410c249094130a0000820190c308)
    (m2 := 0x19240410c208090130a00008201908208)
    (m3 := 0x19240000c208090130a00008201908208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_12 ok_Table2_c52_17

private def t_Table2_c52_19 : NatCert :=
  .branch 94 t_Table2_c52_11 t_Table2_c52_18

private theorem ok_Table2_c52_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c649094134b4130860190c308 10 t_Table2_c52_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x192400008008084134b4130860190c308)
    (m2 := 0x182400008008084124b0030860190c308)
    (m3 := 0x182400008008084124b0030820090c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_11 ok_Table2_c52_18

private def t_Table2_c52_20 : NatCert :=
  .branch 81 t_Table2_c52_10 t_Table2_c52_19

private theorem ok_Table2_c52_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c649294134b4130860190c308 10 t_Table2_c52_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x192404104441014114b4130860190c308)
    (m2 := 0x11040410444101411434110060190c308)
    (m3 := 0x110404104441014114341100601104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_10 ok_Table2_c52_19

private def t_Table2_c52_21 : NatCert :=
  .branch 26 t_Table2_c52_9 t_Table2_c52_20

private theorem ok_Table2_c52_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c649294134b4130860590c308 10 t_Table2_c52_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19240410c649294134b41208600808208)
    (m2 := 0x19240410c649294030a00208600808208)
    (m3 := 0x192404008648294030a00208600808208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_9 ok_Table2_c52_20

private def t_Table2_c52_22 : NatCert :=
  .branch 92 t_Table2_c52_8 t_Table2_c52_21

private theorem ok_Table2_c52_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19240410c749294134b4130860590c308 10 t_Table2_c52_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x192400008009280134b4130860590c308)
    (m2 := 0x92400008009280120a4130860590c308)
    (m3 := 0x92400008009280120a41308201808308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_8 ok_Table2_c52_21

private def t_Table2_c52_23 : NatCert :=
  .branch 116 t_Table2_c52_7 t_Table2_c52_22

private theorem ok_Table2_c52_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19250410c749294134b4130860590c308 10 t_Table2_c52_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x92000008749294134b4130860590c308)
    (m2 := 0x92000008349280124b4130860590c308)
    (m3 := 0x92000008349280124a4120820590c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_7 ok_Table2_c52_22

private def t_Table2_c52_24 : NatCert :=
  .branch 38 t_Table2_c52_6 t_Table2_c52_23

private theorem ok_Table2_c52_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19250410c749294134b4130c60590c308 10 t_Table2_c52_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19250410c749294134a0020020180c308)
    (m2 := 0x19250410c708290034a0020020180c208)
    (m3 := 0x192400008708290034a0020020180c208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_6 ok_Table2_c52_23

private def t_Table2_c52_25 : NatCert :=
  .branch 122 t_Table2_c52_5 t_Table2_c52_24

private theorem ok_Table2_c52_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19650410c749294134b4130c60590c308 10 t_Table2_c52_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8000000c749294134b4130c60590c308)
    (m2 := 0x8000000c249284134b4130c60590c308)
    (m3 := 0x8000000c249284120a4120c20590c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_5 ok_Table2_c52_24

private def t_Table2_c52_26 : NatCert :=
  .branch 32 t_Table2_c52_4 t_Table2_c52_25

private theorem ok_Table2_c52_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19650410c749294134b4130c70590c308 10 t_Table2_c52_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19650410c749294134b40208001808308)
    (m2 := 0x19650410c748290030b00208001808308)
    (m3 := 0x196500008608290030b00208001808308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_4 ok_Table2_c52_25

private def t_Table2_c52_27 : NatCert :=
  .branch 86 t_Table2_c52_3 t_Table2_c52_26

private theorem ok_Table2_c52_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19650410c74d294134b4130c70590c308 10 t_Table2_c52_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x196504008600280034b4130c70590c308)
    (m2 := 0x92404008600280024a4120c30590c308)
    (m3 := 0x92404008600280024a4120c301808208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_3 ok_Table2_c52_26

private def t_Table2_c52_28 : NatCert :=
  .branch 50 t_Table2_c52_2 t_Table2_c52_27

private theorem ok_Table2_c52_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19650410c74d294134b4530c70590c308 10 t_Table2_c52_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19650410c74d294030a0020820590c308)
    (m2 := 0x19650410c609294030a00208205808208)
    (m3 := 0x9240010c609294030a00208205808208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_2 ok_Table2_c52_27

private def t_Table2_c52_29 : NatCert :=
  .branch 80 t_Table2_c52_1 t_Table2_c52_28

private theorem ok_Table2_c52_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19650410c74d394134b4530c70590c308 10 t_Table2_c52_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x196504108608000020b4530c70590c308)
    (m2 := 0x192400108608000020b4120830590c308)
    (m3 := 0x192400108608000020b41208305808208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_1 ok_Table2_c52_28

private def t_Table2_c52_30 : NatCert :=
  .branch 120 t_Table2_c52_0 t_Table2_c52_29

private theorem ok_Table2_c52_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19750410c74d394134b4530c70590c308 10 t_Table2_c52_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x18000000c74d394134b4530c70590c308)
    (m2 := 0x18000000860c290034b4530c70590c308)
    (m3 := 0x18000000860c290030b0030860590c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c52_0 ok_Table2_c52_29

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_52`. -/
theorem Table2_132_chunk_52 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19750410c74d394134b4530c70590c308 10 c = true :=
  ⟨t_Table2_c52_30, ok_Table2_c52_30⟩

private def t_Table2_c53_0 : NatCert :=
  (.leaf [0x19177d8304415f076b040951021f03210322405e034c8002561a2c03, 0x0d53476504])

private theorem ok_Table2_c53_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x920000820c04a10830000100686802288 9 t_Table2_c53_0 = true := by
  decide

private def t_Table2_c53_1 : NatCert :=
  (.leaf [0x197d83035f4f6b65040d491f030417210b270480011a382c03224c5e4004, 0x074302])

private theorem ok_Table2_c53_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x920000820c00092090100108686802888 9 t_Table2_c53_1 = true := by
  decide

private def t_Table2_c53_2 : NatCert :=
  (.leaf [0x0b5127630429471f650405030907042d2c025638801a04224c5e4004, 0x2301215d0f03])

private theorem ok_Table2_c53_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100000028604210810100328e84008aa8 9 t_Table2_c53_2 = true := by
  decide

private def t_Table2_c53_3 : NatCert :=
  (.leaf [0x80015d632f037f61274304816b7b0356382c1a04058302224c5e4004, 0x51012d672103])

private theorem ok_Table2_c53_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8800088a604210090100b08604000020 9 t_Table2_c53_3 = true := by
  decide

private def t_Table2_c53_4 : NatCert :=
  (.leaf [0x0f670349046143094f047f8002530b0256381a2c0463813b034c405e03, 0x6d7302])

private theorem ok_Table2_c53_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x38008208a404892090900100004008a08 9 t_Table2_c53_4 = true := by
  decide

private def t_Table2_c53_5 : NatCert :=
  (.leaf [0x2d092703041f4983034f656b037f80021a382c03073b110356224c4004, 0x431902])

private theorem ok_Table2_c53_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x980000820004092090900308486020288 9 t_Table2_c53_5 = true := by
  decide

private def t_Table2_c53_6 : NatCert :=
  (.leaf [0x5363810365473b1f04834f6d036b070b0322404c5e0456801a3804, 0x5f411903])

private theorem ok_Table2_c53_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb00002828c04890830900000486000880 9 t_Table2_c53_6 = true := by
  decide

private def t_Table2_c53_7 : NatCert :=
  (.leaf [0x63513b034f6d734904657b0281800221110b050456382c03224c405e04, 0x2701])

private theorem ok_Table2_c53_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x308082028404292010900108600020820 9 t_Table2_c53_7 = true := by
  decide

private def t_Table2_c53_8 : NatCert :=
  (.leaf [0x07056b034f498303430f091f04800141177b0356382c1a04224c405e04])

private theorem ok_Table2_c53_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9080008004040920b01001004848082a0 9 t_Table2_c53_8 = true := by
  decide

private def t_Table2_c53_9 : NatCert :=
  (.leaf [0x7321020f03510327096d43047f800256381a2c04070b112f04224c405e04])

private theorem ok_Table2_c53_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x180082000404210090100908604028a88 9 t_Table2_c53_9 = true := by
  decide

private def t_Table2_c53_10 : NatCert :=
  (.leaf [0x6d43614f0449736703047f808103835f3b410422404c5e0456381a2c04, 0x1f01])

private theorem ok_Table2_c53_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb80082082c040920b0900100484000008 9 t_Table2_c53_10 = true := by
  decide

private def t_Table2_c53_11 : NatCert :=
  (.leaf [
    0x11175f7b048349677304291f3b2f04817f800356381a2c04224c405e04,
    0x076b436d0403050f2104534147510409614f2704])

private theorem ok_Table2_c53_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb88082882c04a928b09009286848282a8 10 t_Table2_c53_11 = true := by
  decide

private def t_Table2_c53_12 : NatCert :=
  .branch 11 t_Table2_c53_10 t_Table2_c53_11

private theorem ok_Table2_c53_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb88082882c04a928b0900928684828aa8 10 t_Table2_c53_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb88082882c04a928b0900928684000008)
    (m2 := 0xb88082882c04a928b0900100484000008)
    (m3 := 0xb88082882c040920b0900100484000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_10 ok_Table2_c53_11

private def t_Table2_c53_13 : NatCert :=
  .branch 101 t_Table2_c53_9 t_Table2_c53_12

private theorem ok_Table2_c53_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828a2c04a928b0900928684828aa8 10 t_Table2_c53_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880820004042928b0900928684828aa8)
    (m2 := 0x180082000404210090100928684828aa8)
    (m3 := 0x180082000404210090100908604028aa8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_9 ok_Table2_c53_12

private def t_Table2_c53_14 : NatCert :=
  .branch 99 t_Table2_c53_8 t_Table2_c53_13

private theorem ok_Table2_c53_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aac04a928b0900928684828aa8 10 t_Table2_c53_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880008004040928b0900928684828aa8)
    (m2 := 0x9080008004040920b0100128684828aa8)
    (m3 := 0x9080008004040920b01001004848082a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_8 ok_Table2_c53_13

private def t_Table2_c53_15 : NatCert :=
  .branch 25 t_Table2_c53_7 t_Table2_c53_14

private theorem ok_Table2_c53_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aac04a928b0900928686828aa8 10 t_Table2_c53_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880828aac04a928b0900908600020828)
    (m2 := 0xb880828aac04a92010900108600020820)
    (m3 := 0xb88082028404292010900108600020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_7 ok_Table2_c53_14

private def t_Table2_c53_16 : NatCert :=
  .branch 45 t_Table2_c53_6 t_Table2_c53_15

private theorem ok_Table2_c53_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aac04a928b0900b28686828aa8 10 t_Table2_c53_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880828aac04a928b0900000486828aa8)
    (m2 := 0xb880828a8c04890830900000486000880)
    (m3 := 0xb00002828c04890830900000486000880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_6 ok_Table2_c53_15

private def t_Table2_c53_17 : NatCert :=
  .branch 93 t_Table2_c53_5 t_Table2_c53_16

private theorem ok_Table2_c53_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aae04a928b0900b28686828aa8 10 t_Table2_c53_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880808200040928b0900b28686828aa8)
    (m2 := 0x980000820004092090900308686828aa8)
    (m3 := 0x980000820004092090900308486020288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_5 ok_Table2_c53_16

private def t_Table2_c53_18 : NatCert :=
  .branch 35 t_Table2_c53_4 t_Table2_c53_17

private theorem ok_Table2_c53_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aae04a928b0900b28e86828aa8 10 t_Table2_c53_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880828aae04a928b0900100004008aa8)
    (m2 := 0xb880828aae04892090900100004008a08)
    (m3 := 0xb8008208a404892090900100004008a08) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_4 ok_Table2_c53_17

private def t_Table2_c53_19 : NatCert :=
  .branch 13 t_Table2_c53_3 t_Table2_c53_18

private theorem ok_Table2_c53_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb880828aae04a928b0900b28e8682aaa8 10 t_Table2_c53_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb880828aae04a928b0900b28e04000020)
    (m2 := 0xb880828aae04a92890100b08604000020)
    (m3 := 0xb8808288a604210090100b08604000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_3 ok_Table2_c53_18

private def t_Table2_c53_20 : NatCert :=
  .branch 125 t_Table2_c53_2 t_Table2_c53_19

private theorem ok_Table2_c53_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xba80828aae04a928b0900b28e8682aaa8 10 t_Table2_c53_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1000000aae04a928b0900b28e8682aaa8)
    (m2 := 0x1000000286042108b0900b28e8682aaa8)
    (m3 := 0x100000028604210810100328e8682aaa8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_2 ok_Table2_c53_19

private def t_Table2_c53_21 : NatCert :=
  .branch 87 t_Table2_c53_1 t_Table2_c53_20

private theorem ok_Table2_c53_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xba80828aae0ca928b0900b28e8682aaa8 10 t_Table2_c53_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xba8082820c000920b0900b28e8682aaa8)
    (m2 := 0x920000820c0009209010010868682aaa8)
    (m3 := 0x920000820c00092090100108686802888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_1 ok_Table2_c53_20

private def t_Table2_c53_22 : NatCert :=
  .branch 57 t_Table2_c53_0 t_Table2_c53_21

private theorem ok_Table2_c53_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xba80828aae0ca928b0b00b28e8682aaa8 10 t_Table2_c53_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xba80828aae0ca90830000100e8682aaa8)
    (m2 := 0xba8080820c04a10830000100686802288)
    (m3 := 0x920000820c04a10830000100686802288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c53_0 ok_Table2_c53_21

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_53`. -/
theorem Table2_132_chunk_53 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xba80828aae0ca928b0b00b28e8682aaa8 10 c = true :=
  ⟨t_Table2_c53_22, ok_Table2_c53_22⟩

private def t_Table2_c54_0 : NatCert :=
  (.leaf [0x11210b270439736d49046381653b04203002723638037c8076035e6802, 0x5d7b02572d0503])

private theorem ok_Table2_c54_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3184c2128608002000b41208300020820 9 t_Table2_c54_0 = true := by
  decide

private def t_Table2_c54_1 : NatCert :=
  (.leaf [0x212d05031157813b044f65490330014401205a3e5c0454367c03, 0x395d7b0b046351276d04])

private theorem ok_Table2_c54_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218002028349282104a41208300020820 9 t_Table2_c54_1 = true := by
  decide

private def t_Table2_c54_2 : NatCert :=
  (.leaf [0x5608024c405e031105572d0473494f6d0451270b037a7c760363813b6504, 0x5d7b02393802])

private theorem ok_Table2_c54_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21c48202860c292010b00208000020920 9 t_Table2_c54_2 = true := by
  decide

private def t_Table2_c54_3 : NatCert :=
  (.leaf [0x21112d05046d4f7349046381653b045e303603266e027c76023e01, 0x3927025d0b7b5104])

private theorem ok_Table2_c54_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218486028600282004a4120c200020820 9 t_Table2_c54_3 = true := by
  decide

private def t_Table2_c54_4 : NatCert :=
  (.leaf [0x11210b0504734f6d490463813b65043054362c04260844037c7602, 0x3927022d57517b04])

private theorem ok_Table2_c54_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218482028009282100a4130c200020920 9 t_Table2_c54_4 = true := by
  decide

private def t_Table2_c54_5 : NatCert :=
  (.leaf [0x4c5e40036214026d4f4973041121270b04807c760363813b6504, 0x4401517b025d39055704])

private theorem ok_Table2_c54_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31848202c608292110a00008200120820 9 t_Table2_c54_5 = true := by
  decide

private def t_Table2_c54_6 : NatCert :=
  (.leaf [0x21110b0504736d4f49046381653b047c5e02804c76037a403e03720e02, 0x395d02577b2d5104])

private theorem ok_Table2_c54_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c2028608292014a00200200024820 9 t_Table2_c54_6 = true := by
  decide

private def t_Table2_c54_7 : NatCert :=
  (.leaf [0x73494f6d0472443e4a0411210b05046381653b04320e081404807602, 0x3801392702572d517b04])

private theorem ok_Table2_c54_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x3084c2028008286104b04208200124920 9 t_Table2_c54_7 = true := by
  decide

private def t_Table2_c54_8 : NatCert :=
  (.leaf [0x4432085a0440304c0372360e54043e1462037a807c760422210251016501, 0x4a686e03])

private theorem ok_Table2_c54_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114444124041214114045000600104100 9 t_Table2_c54_8 = true := by
  decide

private def t_Table2_c54_9 : NatCert :=
  (.leaf [0x21112d0504276d026357513b04818002654f49037a224c400432145a03, 0x7b5d0b03])

private theorem ok_Table2_c54_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30c002028248292010804208600120820 9 t_Table2_c54_9 = true := by
  decide

private def t_Table2_c54_10 : NatCert :=
  (.leaf [0x112d27036d73494f04215d050b0463813b6504544a025a08303604446202, 0x575102])

private theorem ok_Table2_c54_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20008202c249286100841208200020920 9 t_Table2_c54_10 = true := by
  decide

private def t_Table2_c54_11 : NatCert :=
  (.leaf [0x210b0503635d6d73045711813b04654f027c76028014620330323603, 0x7b01512d2703])

private theorem ok_Table2_c54_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31848202c208280000845208200120820 9 t_Table2_c54_11 = true := by
  decide

private def t_Table2_c54_12 : NatCert :=
  (.leaf [0x112d27037c36540340682203210b5d05046d4f7349046365813b044c7602, 0x51577b03446e02])

private theorem ok_Table2_c54_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218486128209292110840208600020820 9 t_Table2_c54_12 = true := by
  decide

private def t_Table2_c54_13 : NatCert :=
  (.leaf [
    0x40684c2204215d0b0504326e080e046d734f49046381653b04807c7603,
    0x57517b03112d270336545a3004443e386204])

private theorem ok_Table2_c54_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31848612c249292114945208600024920 10 t_Table2_c54_13 = true := by
  decide

private def t_Table2_c54_14 : NatCert :=
  .branch 20 t_Table2_c54_12 t_Table2_c54_13

private theorem ok_Table2_c54_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31848612c249292114945208600124920 10 t_Table2_c54_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31848612c249292114945208600020820)
    (m2 := 0x31848612c249292110840208600020820)
    (m3 := 0x318486128209292110840208600020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_12 ok_Table2_c54_13

private def t_Table2_c54_15 : NatCert :=
  .branch 74 t_Table2_c54_11 t_Table2_c54_14

private theorem ok_Table2_c54_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31848612c249296114945208600124920 10 t_Table2_c54_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31848612c208280000845208600124920)
    (m2 := 0x31848202c208280000845208200124920)
    (m3 := 0x31848202c208280000845208200120820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_11 ok_Table2_c54_14

private def t_Table2_c54_16 : NatCert :=
  .branch 122 t_Table2_c54_10 t_Table2_c54_15

private theorem ok_Table2_c54_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c48612c249296114945208600124920 10 t_Table2_c54_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20008202c249296114945208600124920)
    (m2 := 0x20008202c249286114945208600124920)
    (m3 := 0x20008202c249286100841208200124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_10 ok_Table2_c54_15

private def t_Table2_c54_17 : NatCert :=
  .branch 114 t_Table2_c54_9 t_Table2_c54_16

private theorem ok_Table2_c54_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c249296114945208600124920 10 t_Table2_c54_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30c002028249296114945208600124920)
    (m2 := 0x30c002028248292010945208600124920)
    (m3 := 0x30c002028248292010804208600124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_9 ok_Table2_c54_16

private def t_Table2_c54_18 : NatCert :=
  .branch 57 t_Table2_c54_8 t_Table2_c54_17

private theorem ok_Table2_c54_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c249296114b45208600124920 10 t_Table2_c54_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c612c249294114045000600124920)
    (m2 := 0x31c4c4124041214114045000600104100)
    (m3 := 0x114444124041214114045000600104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_8 ok_Table2_c54_17

private def t_Table2_c54_19 : NatCert :=
  .branch 94 t_Table2_c54_7 t_Table2_c54_18

private theorem ok_Table2_c54_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c649296114b45208600124920 10 t_Table2_c54_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c2028008286114b45208600124920)
    (m2 := 0x3084c2028008286104b04208600124920)
    (m3 := 0x3084c2028008286104b04208200124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_7 ok_Table2_c54_18

private def t_Table2_c54_20 : NatCert :=
  .branch 38 t_Table2_c54_6 t_Table2_c54_19

private theorem ok_Table2_c54_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c649296114b4520c600124920 10 t_Table2_c54_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c612c649296114a00200200024920)
    (m2 := 0x31c4c612c608292014a00200200024820)
    (m3 := 0x31c4c2028608292014a00200200024820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_6 ok_Table2_c54_19

private def t_Table2_c54_21 : NatCert :=
  .branch 44 t_Table2_c54_5 t_Table2_c54_20

private theorem ok_Table2_c54_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c649296114b4530c600124920 10 t_Table2_c54_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c612c649296110a00008200124920)
    (m2 := 0x31c4c612c608292110a00008200120820)
    (m3 := 0x31848202c608292110a00008200120820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_5 ok_Table2_c54_20

private def t_Table2_c54_22 : NatCert :=
  .branch 92 t_Table2_c54_4 t_Table2_c54_21

private theorem ok_Table2_c54_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c749296114b4530c600124920 10 t_Table2_c54_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c2028009282114b4530c600124920)
    (m2 := 0x218482028009282100a4130c600124920)
    (m3 := 0x218482028009282100a4130c200020920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_4 ok_Table2_c54_21

private def t_Table2_c54_23 : NatCert :=
  .branch 86 t_Table2_c54_3 t_Table2_c54_22

private theorem ok_Table2_c54_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c74d296114b4530c600124920 10 t_Table2_c54_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c6028600282014b4530c600124920)
    (m2 := 0x218486028600282004a4120c200124920)
    (m3 := 0x218486028600282004a4120c200020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_3 ok_Table2_c54_22

private def t_Table2_c54_24 : NatCert :=
  .branch 32 t_Table2_c54_2 t_Table2_c54_23

private theorem ok_Table2_c54_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c4c612c74d296114b4530c700124920 10 t_Table2_c54_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c4c612c74d296114b40208000020920)
    (m2 := 0x31c4c612c74c292010b00208000020920)
    (m3 := 0x31c48202860c292010b00208000020920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_2 ok_Table2_c54_23

private def t_Table2_c54_25 : NatCert :=
  .branch 116 t_Table2_c54_1 t_Table2_c54_24

private theorem ok_Table2_c54_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c5c612c74d296114b4530c700124920 10 t_Table2_c54_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x21800202874d296114b4530c700124920)
    (m2 := 0x218002028349282104b4530c700124920)
    (m3 := 0x218002028349282104a41208300124920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_1 ok_Table2_c54_24

private def t_Table2_c54_26 : NatCert :=
  .branch 80 t_Table2_c54_0 t_Table2_c54_25

private theorem ok_Table2_c54_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c5c612c74d396114b4530c700124920 10 t_Table2_c54_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c5c6128608002000b4530c700124920)
    (m2 := 0x3184c2128608002000b41208300124920)
    (m3 := 0x3184c2128608002000b41208300020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c54_0 ok_Table2_c54_25

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_54`. -/
theorem Table2_132_chunk_54 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c5c612c74d396114b4530c700124920 10 c = true :=
  ⟨t_Table2_c54_26, ok_Table2_c54_26⟩

end ForbiddenDifferences
