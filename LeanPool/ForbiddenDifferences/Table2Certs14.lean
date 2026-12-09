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
# Branch-and-Bound Certificates for Table2 (Part 14)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c35_0 : NatCert :=
  (.leaf [0x1325076b0471771f83046e0140745022045e5a0278767c034a4c4b03, 0x2b7d410d04])

private theorem ok_Table2_c35_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x831d2480044011c030000082480082080 8 t_Table2_c35_0 = true := by
  decide

private def t_Table2_c35_1 : NatCert :=
  (.leaf [0x74406e034a504c22045e5a0278767c0303016b01737f02715302])

private theorem ok_Table2_c35_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x915a4800440914010000000400000008 8 t_Table2_c35_1 = true := by
  decide

private def t_Table2_c35_2 : NatCert :=
  (.leaf [0x4a506e03744c225e0478767c0303014041024b7f02730d7103])

private theorem ok_Table2_c35_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x915a400040011c030000000400002008 8 t_Table2_c35_2 = true := by
  decide

private def t_Table2_c35_3 : NatCert :=
  (.leaf [0x744c220340504a6e045e5a0241256b0378767c032b1f030383737f03, 0x476502])

private theorem ok_Table2_c35_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x891584820440114830000082480000008 8 t_Table2_c35_3 = true := by
  decide

private def t_Table2_c35_4 : NatCert :=
  (.leaf [
    0x0d2b07030473694b7f044a504c2204405e746e047d7c0278765a03,
    0x711f53770483136547046b415f2504])

private theorem ok_Table2_c35_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1da4a20c4091c830000082480082088 9 t_Table2_c35_4 = true := by
  decide

private def t_Table2_c35_5 : NatCert :=
  .branch 17 t_Table2_c35_3 t_Table2_c35_4

private theorem ok_Table2_c35_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1da4a20c4091c8300000824800a2088 9 t_Table2_c35_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b1da4a20c4091c830000082480000008)
    (m2 := 0x8b1da4a20c4091c830000082480000008)
    (m3 := 0x8b1da4820440114830000082480000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_3 ok_Table2_c35_4

private def t_Table2_c35_6 : NatCert :=
  .branch 89 t_Table2_c35_2 t_Table2_c35_5

private theorem ok_Table2_c35_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1da4a20c6091c8300000824800a2088 9 t_Table2_c35_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b1da400040011c0300000824800a2088)
    (m2 := 0x915a400040011c0300000004800a2088)
    (m3 := 0x915a400040011c030000000400002008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_2 ok_Table2_c35_5

private def t_Table2_c35_7 : NatCert :=
  .branch 59 t_Table2_c35_1 t_Table2_c35_6

private theorem ok_Table2_c35_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1da4a20c6091c8308000824800a2088 9 t_Table2_c35_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b1da4a20c609140100000024800a2088)
    (m2 := 0x8b1da4800440914010000000400000008)
    (m3 := 0x915a4800440914010000000400000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_1 ok_Table2_c35_6

private def t_Table2_c35_8 : NatCert :=
  .branch 99 t_Table2_c35_0 t_Table2_c35_7

private theorem ok_Table2_c35_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1da4a28c6091c8308000824800a2088 9 t_Table2_c35_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b1d2480044011c8308000824800a2088)
    (m2 := 0x831d2480044011c0300000824800a2088)
    (m3 := 0x831d2480044011c030000082480082088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_0 ok_Table2_c35_7

private def t_Table2_c35_9 : NatCert :=
  (.leaf [0x5c014c5e401804628044037c787603631b02694b025f537103])

private theorem ok_Table2_c35_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11142020cd00818110000000009000000 8 t_Table2_c35_9 = true := by
  decide

private def t_Table2_c35_10 : NatCert :=
  (.leaf [0x637f1b03734b0303781814031f3b8303110d5303404402807c7603, 0x624c5c5e04])

private theorem ok_Table2_c35_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99148000c500818110800000089122008 8 t_Table2_c35_10 = true := by
  decide

private def t_Table2_c35_11 : NatCert :=
  (.leaf [0x4c01805c6214047c1802787677034044027f1b024b7303031f4702])

private theorem ok_Table2_c35_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x191c80004100018910000000089100008 8 t_Table2_c35_11 = true := by
  decide

private def t_Table2_c35_12 : NatCert :=
  (.leaf [0x184c5e03805c621404404402787c76037f1b0219715303730302])

private theorem ok_Table2_c35_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1914a000450081011000000000b100008 8 t_Table2_c35_12 = true := by
  decide

private def t_Table2_c35_13 : NatCert :=
  (.leaf [0x5c014c4b027f1b026369030319414703405e7c0318140262804403])

private theorem ok_Table2_c35_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19000020c50001893000000000b100008 8 t_Table2_c35_13 = true := by
  decide

private def t_Table2_c35_14 : NatCert :=
  (.leaf [0x417d8303710d070319251f0340185e037c7602805c14037844024c4b02])

private theorem ok_Table2_c35_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x931420000500018130000002083102080 8 t_Table2_c35_14 = true := by
  decide

private def t_Table2_c35_15 : NatCert :=
  (.leaf [
    0x191f7f1b0473694b03044c185e0380625c14044044027c787603,
    0x710d1107045953257d044183476504])

private theorem ok_Table2_c35_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b14a022452081893000000208b122088 9 t_Table2_c35_15 = true := by
  decide

private def t_Table2_c35_16 : NatCert :=
  .branch 99 t_Table2_c35_14 t_Table2_c35_15

private theorem ok_Table2_c35_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b14a022c52081893000000208b122088 9 t_Table2_c35_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b142000050001893000000208b122088)
    (m2 := 0x93142000050001813000000208b122088)
    (m3 := 0x931420000500018130000002083102088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_14 ok_Table2_c35_15

private def t_Table2_c35_17 : NatCert :=
  .branch 119 t_Table2_c35_13 t_Table2_c35_16

private theorem ok_Table2_c35_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1ca022c52081893000000208b122088 9 t_Table2_c35_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19000020c52081893000000208b122088)
    (m2 := 0x19000020c50001893000000208b122088)
    (m3 := 0x19000020c50001893000000000b122088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_13 ok_Table2_c35_16

private def t_Table2_c35_18 : NatCert :=
  .branch 59 t_Table2_c35_12 t_Table2_c35_17

private theorem ok_Table2_c35_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1ca022c52081893080000208b122088 9 t_Table2_c35_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b1ca022c52081011000000208b122088)
    (m2 := 0x9b1ca000450081011000000000b100008)
    (m3 := 0x1914a000450081011000000000b100008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_12 ok_Table2_c35_17

private def t_Table2_c35_19 : NatCert :=
  .branch 95 t_Table2_c35_11 t_Table2_c35_18

private theorem ok_Table2_c35_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1ca022cd2081893080000208b122088 9 t_Table2_c35_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b1c8000410001893080000208b122088)
    (m2 := 0x191c8000410001891000000208b122088)
    (m3 := 0x191c80004100018910000000089100008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_11 ok_Table2_c35_18

private def t_Table2_c35_20 : NatCert :=
  .branch 107 t_Table2_c35_10 t_Table2_c35_19

private theorem ok_Table2_c35_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1ca0a2cd2081893080000208b122088 9 t_Table2_c35_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99148000c50081893080000208b122088)
    (m2 := 0x99148000c50081811080000208b122088)
    (m3 := 0x99148000c500818110800000089122088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_10 ok_Table2_c35_19

private def t_Table2_c35_21 : NatCert :=
  .branch 19 t_Table2_c35_9 t_Table2_c35_20

private theorem ok_Table2_c35_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b1ca0a2cd2081893080000208b1a2088 9 t_Table2_c35_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b1ca0a2cd20818930800000009000000)
    (m2 := 0x9b1ca0a2cd20818110000000009000000)
    (m3 := 0x9b1ca020cd00818110000000009000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_9 ok_Table2_c35_20

private def t_Table2_c35_22 : NatCert :=
  (.leaf [0x4c22405e046301563880035f5371032b1b02694b02])

private theorem ok_Table2_c35_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100020208c04818010100080408000000 8 t_Table2_c35_22 = true := by
  decide

private def t_Table2_c35_23 : NatCert :=
  (.leaf [0x4c7630035a560222383e0354367c18046301535f71032b1b02694b02])

private theorem ok_Table2_c35_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10420208845818004141080409000000 8 t_Table2_c35_23 = true := by
  decide

private def t_Table2_c35_24 : NatCert :=
  (.leaf [0x225e4018045f536303505a26031b2b024c7a8003694b02])

private theorem ok_Table2_c35_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104000208c40918010000084409000000 8 t_Table2_c35_24 = true := by
  decide

private def t_Table2_c35_25 : NatCert :=
  (.leaf [0x54205a03263862030e0802631b02535f2b7104807602694b02])

private theorem ok_Table2_c35_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10042020c841808000100084108004100 8 t_Table2_c35_25 = true := by
  decide

private def t_Table2_c35_26 : NatCert :=
  (.leaf [
    0x5a2026300436540e18047a807c760469631b034a4c4b03535f2b7104,
    0x56087450045c68225e0438623e4404])

private theorem ok_Table2_c35_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11452030cd4591c104141084509004100 9 t_Table2_c35_26 = true := by
  decide

private def t_Table2_c35_27 : NatCert :=
  .branch 64 t_Table2_c35_25 t_Table2_c35_26

private theorem ok_Table2_c35_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11452030cd4591c114141084509004100 9 t_Table2_c35_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11452030cd45808000100084509004100)
    (m2 := 0x11442020c841808000100084108004100)
    (m3 := 0x10042020c841808000100084108004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_25 ok_Table2_c35_26

private def t_Table2_c35_28 : NatCert :=
  .branch 114 t_Table2_c35_24 t_Table2_c35_27

private theorem ok_Table2_c35_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11456030cd4591c114141084509004100 9 t_Table2_c35_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x104000208d4591c114141084509004100)
    (m2 := 0x104000208c40918010141084509004100)
    (m3 := 0x104000208c40918010000084409004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_24 ok_Table2_c35_27

private def t_Table2_c35_29 : NatCert :=
  .branch 110 t_Table2_c35_23 t_Table2_c35_28

private theorem ok_Table2_c35_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11456430cd4591c114141084509004100 9 t_Table2_c35_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1042020884591c114141084509004100)
    (m2 := 0x10420208845818004141084509004100)
    (m3 := 0x10420208845818004141080409004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_23 ok_Table2_c35_28

private def t_Table2_c35_30 : NatCert :=
  .branch 120 t_Table2_c35_22 t_Table2_c35_29

private theorem ok_Table2_c35_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11556430cd4591c114141084509004100 9 t_Table2_c35_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10002020cd4591c114141084509004100)
    (m2 := 0x100020208c04818014141084509004100)
    (m3 := 0x100020208c04818010100080409004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_22 ok_Table2_c35_29

private def t_Table2_c35_31 : NatCert :=
  (.leaf [0x4022185e044c7a80034b4102030d0250142603197f1b03])

private theorem ok_Table2_c35_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18400000040011803000000440b102008 8 t_Table2_c35_31 = true := by
  decide

private def t_Table2_c35_32 : NatCert :=
  (.leaf [
    0x7725076b04474b4103697f631b04225e401804145a5026044c7a8003,
    0x2b031f19047d110d5304655f3b8304])

private theorem ok_Table2_c35_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4800a28c4091883080008648b122088 9 t_Table2_c35_32 = true := by
  decide

private def t_Table2_c35_33 : NatCert :=
  .branch 89 t_Table2_c35_31 t_Table2_c35_32

private theorem ok_Table2_c35_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4800a28c6091883080008648b122088 9 t_Table2_c35_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a480000040011803080008648b122088)
    (m2 := 0x18400000040011803000000448b122088)
    (m3 := 0x18400000040011803000000440b102008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_31 ok_Table2_c35_32

private def t_Table2_c35_34 : NatCert :=
  (.leaf [
    0x7d537111045907256b04637f1b0369734b03044c22405e0456803803,
    0x2b19025f3b410d0447651f8304])

private theorem ok_Table2_c35_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a00a0a28c2481883090008248a022088 9 t_Table2_c35_34 = true := by
  decide

private def t_Table2_c35_35 : NatCert :=
  (.leaf [0x440130015a203e5c04114b02697f63035436187c046b7702])

private theorem ok_Table2_c35_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90800a08141008104041000101020000 8 t_Table2_c35_35 = true := by
  decide

private def t_Table2_c35_36 : NatCert :=
  (.leaf [0x7d530d0377716b0704595f658304440130015436187c045a203e5c04])

private theorem ok_Table2_c35_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830820820961800104041000101002080 7 t_Table2_c35_36 = true := by
  decide

private def t_Table2_c35_37 : NatCert :=
  (.leaf [0x19711f8304776b2507045359656304440130015436187c045a203e5c04, 0x5f7d0d03])

private theorem ok_Table2_c35_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830820828961800104041002183002080 8 t_Table2_c35_37 = true := by
  decide

private def t_Table2_c35_38 : NatCert :=
  .branch 27 t_Table2_c35_36 t_Table2_c35_37

private theorem ok_Table2_c35_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x83082082896180010404100218b002080 8 t_Table2_c35_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830820828961800104041000101002080)
    (m2 := 0x830820828961800104041000101002080)
    (m3 := 0x830820820961800104041000101002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_36 ok_Table2_c35_37

private def t_Table2_c35_39 : NatCert :=
  (.leaf [0x440130015436187c045a203e5c041b7f02770147011f0302])

private theorem ok_Table2_c35_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90800000141000904041000189000008 8 t_Table2_c35_39 = true := by
  decide

private def t_Table2_c35_40 : NatCert :=
  (.leaf [0x440130015a203e5c043b830236187c036b017f1b02070302])

private theorem ok_Table2_c35_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x890000800140000104841000109000088 8 t_Table2_c35_40 = true := by
  decide

private def t_Table2_c35_41 : NatCert :=
  (.leaf [0x300144016911631b045a203e5c04256b0207030d035436187c04])

private theorem ok_Table2_c35_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000a08141000104041002109022088 8 t_Table2_c35_41 = true := by
  decide

private def t_Table2_c35_42 : NatCert :=
  (.leaf [0x7d77711104190d07030469631b7f04440130015436187c045a203e5c04, 0x591f3b2504656b474104])

private theorem ok_Table2_c35_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb0820a2816100092484100218b022088 9 t_Table2_c35_42 = true := by
  decide

private def t_Table2_c35_43 : NatCert :=
  .branch 131 t_Table2_c35_41 t_Table2_c35_42

private theorem ok_Table2_c35_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0820a2816100092484100218b022088 9 t_Table2_c35_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10000a2816100092484100218b022088)
    (m2 := 0x10000a0814100092484100218b022088)
    (m3 := 0x10000a0814100010404100218b022088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_41 ok_Table2_c35_42

private def t_Table2_c35_44 : NatCert :=
  .branch 83 t_Table2_c35_40 t_Table2_c35_43

private theorem ok_Table2_c35_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0820a2816180092484100218b022088 9 t_Table2_c35_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0820a0014000010484100218b022088)
    (m2 := 0x89000080014000010484100010b022088)
    (m3 := 0x890000800140000104841000109000088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_40 ok_Table2_c35_43

private def t_Table2_c35_45 : NatCert :=
  .branch 95 t_Table2_c35_39 t_Table2_c35_44

private theorem ok_Table2_c35_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0820a2896180092484100218b022088 9 t_Table2_c35_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b080000014100092484100218b022088)
    (m2 := 0x9080000014100090404100218b022088)
    (m3 := 0x90800000141000904041000189000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_39 ok_Table2_c35_44

private def t_Table2_c35_46 : NatCert :=
  .branch 75 t_Table2_c35_38 t_Table2_c35_45

private theorem ok_Table2_c35_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0820a2896180892484100218b022088 9 t_Table2_c35_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0820a2896180010404100218b022088)
    (m2 := 0x83082082896180010404100218b022088)
    (m3 := 0x83082082896180010404100218b002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_38 ok_Table2_c35_45

private def t_Table2_c35_47 : NatCert :=
  .branch 43 t_Table2_c35_35 t_Table2_c35_46

private theorem ok_Table2_c35_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0820a2896180892484108218b022088 9 t_Table2_c35_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0820a28961808924041000101022088)
    (m2 := 0x8b0820a28141008104041000101020000)
    (m3 := 0x90800a08141008104041000101020000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_35 ok_Table2_c35_46

private def t_Table2_c35_48 : NatCert :=
  (.leaf [0x190d021f2002712b7d83047707256b040e38540314265a08048076024b01])

private theorem ok_Table2_c35_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x920c20800041008000100086182106180 8 t_Table2_c35_48 = true := by
  decide

private def t_Table2_c35_49 : NatCert :=
  (.leaf [0x3862020e2054037f1b0273034b03190d710314260803807602])

private theorem ok_Table2_c35_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1804a000400100800010000410a106108 8 t_Table2_c35_49 = true := by
  decide

private def t_Table2_c35_50 : NatCert :=
  (.leaf [0x20620226385403140e08035a7602807f0269114b03776b02])

private theorem ok_Table2_c35_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x180c00a04041008000100004100124100 8 t_Table2_c35_50 = true := by
  decide

private def t_Table2_c35_51 : NatCert :=
  (.leaf [0x5f7d256b041f197f1b047369034b040e2054031426386204070802, 0x7111530d0465473b8304])

private theorem ok_Table2_c35_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a00a0a2480180880090000618a126188 8 t_Table2_c35_51 = true := by
  decide

private def t_Table2_c35_52 : NatCert :=
  (.leaf [
    0x5f7d256b041f197f1b0469034b030e205403143880620473077703,
    0x08265a037111530d0465473b8304])

private theorem ok_Table2_c35_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a08a0a2484180880090000618a126188 9 t_Table2_c35_52 = true := by
  decide

private def t_Table2_c35_53 : NatCert :=
  .branch 118 t_Table2_c35_51 t_Table2_c35_52

private theorem ok_Table2_c35_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0ca0a2484180880090000618a126188 9 t_Table2_c35_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a00a0a2484180880090000618a126188)
    (m2 := 0x8a00a0a2480180880090000618a126188)
    (m3 := 0x8a00a0a2480180880090000618a126188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_51 ok_Table2_c35_52

private def t_Table2_c35_54 : NatCert :=
  .branch 43 t_Table2_c35_50 t_Table2_c35_53

private theorem ok_Table2_c35_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0ca0a2484180880090008618a126188 9 t_Table2_c35_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a0ca0a24841808800100004100126188)
    (m2 := 0x9a0ca0a24041008000100004100124100)
    (m3 := 0x180c00a04041008000100004100124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_50 ok_Table2_c35_53

private def t_Table2_c35_55 : NatCert :=
  .branch 89 t_Table2_c35_49 t_Table2_c35_54

private theorem ok_Table2_c35_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0ca0a2486180880090008618a126188 9 t_Table2_c35_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a0ca000400100800090008618a126188)
    (m2 := 0x1804a000400100800010000418a126188)
    (m3 := 0x1804a000400100800010000410a106108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_49 ok_Table2_c35_54

private def t_Table2_c35_56 : NatCert :=
  .branch 99 t_Table2_c35_48 t_Table2_c35_55

private theorem ok_Table2_c35_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0ca0a2c86180880090008618a126188 9 t_Table2_c35_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a0c2080004100880090008618a126188)
    (m2 := 0x920c2080004100800010008618a126188)
    (m3 := 0x920c20800041008000100086182106188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_48 ok_Table2_c35_55

private def t_Table2_c35_57 : NatCert :=
  (.leaf [0x7a01801462037630025e7c361804110169637f03776b02])

private theorem ok_Table2_c35_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c00a0c400000000041000001120000 8 t_Table2_c35_57 = true := by
  decide

private def t_Table2_c35_58 : NatCert :=
  (.leaf [0x300154361803260844037c7602114b0269637f03776b02])

private theorem ok_Table2_c35_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90c00a08001008100041004001020100 8 t_Table2_c35_58 = true := by
  decide

private def t_Table2_c35_59 : NatCert :=
  (.leaf [0x4c76027f4b027c185e03560e02691163037a803e03776b02])

private theorem ok_Table2_c35_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c00a08404018004000000001024000 8 t_Table2_c35_59 = true := by
  decide

private def t_Table2_c35_60 : NatCert :=
  (.leaf [
    0x56500e14044c5e2218045a360830047a80767c044b110269637f03776b02,
    0x626e20680454443e3804])

private theorem ok_Table2_c35_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c04b0c445118104141000501124100 9 t_Table2_c35_60 = true := by
  decide

private def t_Table2_c35_61 : NatCert :=
  .branch 38 t_Table2_c35_59 t_Table2_c35_60

private theorem ok_Table2_c35_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c04b0c445118104141004501124100 9 t_Table2_c35_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194c04b0c445118104000000001024100)
    (m2 := 0x194c04b0c404018004000000001024000)
    (m3 := 0x194c00a08404018004000000001024000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_59 ok_Table2_c35_60

private def t_Table2_c35_62 : NatCert :=
  .branch 92 t_Table2_c35_58 t_Table2_c35_61

private theorem ok_Table2_c35_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c04b0c545118104141004501124100 9 t_Table2_c35_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194c00a08001008104141004501124100)
    (m2 := 0x90c00a08001008100041004501124100)
    (m3 := 0x90c00a08001008100041004001020100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_58 ok_Table2_c35_61

private def t_Table2_c35_63 : NatCert :=
  .branch 74 t_Table2_c35_57 t_Table2_c35_62

private theorem ok_Table2_c35_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194c04b0c54511c104141004501124100 9 t_Table2_c35_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194c04b0c400000000041004501124100)
    (m2 := 0x194c00a0c400000000041000001124100)
    (m3 := 0x194c00a0c400000000041000001120000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_57 ok_Table2_c35_62

private def t_Table2_c35_64 : NatCert :=
  (.leaf [0x300154367c1804260844031f7f1b037303027776024b4702])

private theorem ok_Table2_c35_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90c80000001008900041004089000108 8 t_Table2_c35_64 = true := by
  decide

private def t_Table2_c35_65 : NatCert :=
  (.leaf [0x18013630025453027f1b022608440319716b037303027c7602])

private theorem ok_Table2_c35_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x904a080000180010004100400b000108 8 t_Table2_c35_65 = true := by
  decide

private def t_Table2_c35_66 : NatCert :=
  (.leaf [
    0x4125076b047f631b0373694b030454367c180426084403307602,
    0x7711597d0471190d53041f65478304])

private theorem ok_Table2_c35_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0ca0a2802180892004100608b022188 9 t_Table2_c35_66 = true := by
  decide

private def t_Table2_c35_67 : NatCert :=
  .branch 59 t_Table2_c35_65 t_Table2_c35_66

private theorem ok_Table2_c35_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0ca0a2802180892084100608b022188 9 t_Table2_c35_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0ca0a2802180010004100608b022188)
    (m2 := 0x8b0ca080000180010004100400b000108)
    (m3 := 0x904a080000180010004100400b000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_65 ok_Table2_c35_66

private def t_Table2_c35_68 : NatCert :=
  .branch 95 t_Table2_c35_64 t_Table2_c35_67

private theorem ok_Table2_c35_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0ca0a2882180892084100608b022188 9 t_Table2_c35_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0c8000000100892084100608b022188)
    (m2 := 0x90c8000000100890004100608b022188)
    (m3 := 0x90c80000001008900041004089000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_64 ok_Table2_c35_67

private def t_Table2_c35_69 : NatCert :=
  (.leaf [0x1b7f024c76021f59027c185e0377117103560e02736303037a803e03])

private theorem ok_Table2_c35_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca0008424010004000000089024008 8 t_Table2_c35_69 = true := by
  decide

private def t_Table2_c35_70 : NatCert :=
  (.leaf [0x73631b7f04626e02684c2203771171031f0302380e027a807c03])

private theorem ok_Table2_c35_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1948a410c000010000100000488024008 8 t_Table2_c35_70 = true := by
  decide

private def t_Table2_c35_71 : NatCert :=
  (.leaf [0x4c5e18037c76025008021b7f025901117771037a56380373630303])

private theorem ok_Table2_c35_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94ca0008424110000100000009020108 8 t_Table2_c35_71 = true := by
  decide

private def t_Table2_c35_72 : NatCert :=
  (.leaf [0x590173631b7f04771171037630027c3618031f03025e6e023e01])

private theorem ok_Table2_c35_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90ca4008420000004041000089020008 8 t_Table2_c35_72 = true := by
  decide

private def t_Table2_c35_73 : NatCert :=
  (.leaf [0x731b7f0363590211777103180108363003544a021f0302446202])

private theorem ok_Table2_c35_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x808a000c021004100041000089020108 8 t_Table2_c35_73 = true := by
  decide

private def t_Table2_c35_74 : NatCert :=
  (.leaf [0x731b7f0362806e036359021171027776021408021f0302684c2203])

private theorem ok_Table2_c35_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x180ca410c020010000000000488120108 8 t_Table2_c35_74 = true := by
  decide

private def t_Table2_c35_75 : NatCert :=
  (.leaf [0x731b7f03624402683e2203635902771171034c5e30031f030280767c03])

private theorem ok_Table2_c35_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190ca010c420010104001000488020008 8 t_Table2_c35_75 = true := by
  decide

private def t_Table2_c35_76 : NatCert :=
  (.leaf [0x3e4a5022044c7630031b7f025e36187c041f59027711710363730303, 0x62388014040868446e04])

private theorem ok_Table2_c35_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190ca410c420114104141000489120108 9 t_Table2_c35_76 = true := by
  decide

private def t_Table2_c35_77 : NatCert :=
  .branch 14 t_Table2_c35_75 t_Table2_c35_76

private theorem ok_Table2_c35_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190ca410c420114104141000489124108 9 t_Table2_c35_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x190ca410c420114104141000488020008)
    (m2 := 0x190ca410c420114104001000488020008)
    (m3 := 0x190ca410c420010104001000488020008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_75 ok_Table2_c35_76

private def t_Table2_c35_78 : NatCert :=
  .branch 84 t_Table2_c35_74 t_Table2_c35_77

private theorem ok_Table2_c35_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190ca410c421114104141000489124108 9 t_Table2_c35_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x190ca410c020010004141000489124108)
    (m2 := 0x180ca410c020010000000000489124108)
    (m3 := 0x180ca410c020010000000000488120108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_74 ok_Table2_c35_77

private def t_Table2_c35_79 : NatCert :=
  .branch 122 t_Table2_c35_73 t_Table2_c35_78

private theorem ok_Table2_c35_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca410c421114104141000489124108 9 t_Table2_c35_79 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x808a000c421114104141000489124108)
    (m2 := 0x808a000c021004104141000489124108)
    (m3 := 0x808a000c021004100041000089124108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_73 ok_Table2_c35_78

private def t_Table2_c35_80 : NatCert :=
  .branch 86 t_Table2_c35_72 t_Table2_c35_79

private theorem ok_Table2_c35_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca410c425114104141000489124108 9 t_Table2_c35_80 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194ca4008420000004141000489124108)
    (m2 := 0x90ca4008420000004041000089124108)
    (m3 := 0x90ca4008420000004041000089020008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_72 ok_Table2_c35_79

private def t_Table2_c35_81 : NatCert :=
  .branch 32 t_Table2_c35_71 t_Table2_c35_80

private theorem ok_Table2_c35_81 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca410c425114104141000589124108 9 t_Table2_c35_81 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194ca410c425114104140000009020108)
    (m2 := 0x194ca410c424110000100000009020108)
    (m3 := 0x194ca0008424110000100000009020108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_71 ok_Table2_c35_80

private def t_Table2_c35_82 : NatCert :=
  .branch 90 t_Table2_c35_70 t_Table2_c35_81

private theorem ok_Table2_c35_82 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca410c465114104141000589124108 9 t_Table2_c35_82 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194ca410c000010104141000589124108)
    (m2 := 0x1948a410c000010000100000589124108)
    (m3 := 0x1948a410c000010000100000488024008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_70 ok_Table2_c35_81

private def t_Table2_c35_83 : NatCert :=
  .branch 38 t_Table2_c35_69 t_Table2_c35_82

private theorem ok_Table2_c35_83 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194ca410c465114104141004589124108 9 t_Table2_c35_83 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194ca410c465114104000000089024108)
    (m2 := 0x194ca410c424010004000000089024008)
    (m3 := 0x194ca0008424010004000000089024008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_69 ok_Table2_c35_82

private def t_Table2_c35_84 : NatCert :=
  (.leaf [0x3630024c5e2203180e14037a7c76034b0302197f1b03730d7103])

private theorem ok_Table2_c35_84 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x944a000040001800004100040b106008 8 t_Table2_c35_84 = true := by
  decide

private def t_Table2_c35_85 : NatCert :=
  (.leaf [
    0x4c225e180426365430047a807c76044b0302737f1b03190d7103,
    0x625614380408500e6e0420684a3e04])

private theorem ok_Table2_c35_85 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1944a410440511c00414100450b106108 9 t_Table2_c35_85 = true := by
  decide

private def t_Table2_c35_86 : NatCert :=
  .branch 68 t_Table2_c35_84 t_Table2_c35_85

private theorem ok_Table2_c35_86 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1944a410440511c10414100450b106108 9 t_Table2_c35_86 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1944a410440001800004100450b106108)
    (m2 := 0x1944a000040001800004100040b106108)
    (m3 := 0x944a000040001800004100040b106008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_84 ok_Table2_c35_85

private def t_Table2_c35_87 : NatCert :=
  (.leaf [0x1971070d045f257d6b04626e02631b020814028076027a682203, 0x7783651f04])

private theorem ok_Table2_c35_87 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x924c2492c80000000000000248a102180 8 t_Table2_c35_87 = true := by
  decide

private def t_Table2_c35_88 : NatCert :=
  (.leaf [
    0x075f253b046963111b04191f0d030480626e03081402777602687a4c2204,
    0x6b71654704737d7f8304])

private theorem ok_Table2_c35_88 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4ca4b2c80001080080000248a122188 9 t_Table2_c35_88 = true := by
  decide

private def t_Table2_c35_89 : NatCert :=
  .branch 75 t_Table2_c35_87 t_Table2_c35_88

private theorem ok_Table2_c35_89 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4ca4b2c80001880080000248a122188 9 t_Table2_c35_89 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a4ca4b2c80000000000000248a122188)
    (m2 := 0x924c2492c80000000000000248a122188)
    (m3 := 0x924c2492c80000000000000248a102180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_87 ok_Table2_c35_88

private def t_Table2_c35_90 : NatCert :=
  (.leaf [0x4c50027c011808027677027f1b027303027a5638034b4702])

private theorem ok_Table2_c35_90 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94c80000004118800100000009000108 8 t_Table2_c35_90 = true := by
  decide

private def t_Table2_c35_91 : NatCert :=
  (.leaf [0x4b01085002654702185e0256380269631b030307024c7a7603])

private theorem ok_Table2_c35_91 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x4400228404118800100000009000188 8 t_Table2_c35_91 = true := by
  decide

private def t_Table2_c35_92 : NatCert :=
  (.leaf [0x65473b83041925076b047f631b0373694b0304185e02500802563802, 0x71110d5304])

private theorem ok_Table2_c35_92 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8800a0a2840490880090000200b022188 8 t_Table2_c35_92 = true := by
  decide

private def t_Table2_c35_93 : NatCert :=
  (.leaf [0x3b65478304197f1b0373696303044b4c02500802185e7c037a563803, 0x710d11530477076b2504])

private theorem ok_Table2_c35_93 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8948a0a2840491880090000200b022188 9 t_Table2_c35_93 = true := by
  decide

private def t_Table2_c35_94 : NatCert :=
  .branch 118 t_Table2_c35_92 t_Table2_c35_93

private theorem ok_Table2_c35_94 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x894ca0a2840491880090000200b022188 9 t_Table2_c35_94 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8800a0a2840491880090000200b022188)
    (m2 := 0x8800a0a2840490880090000200b022188)
    (m3 := 0x8800a0a2840490880090000200b022188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_92 ok_Table2_c35_93

private def t_Table2_c35_95 : NatCert :=
  .branch 125 t_Table2_c35_91 t_Table2_c35_94

private theorem ok_Table2_c35_95 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b4ca0a2840491880090000200b022188 9 t_Table2_c35_95 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x440022840491880090000200b022188)
    (m2 := 0x440022840411880090000200b022188)
    (m3 := 0x440022840411880010000000b022188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_91 ok_Table2_c35_94

private def t_Table2_c35_96 : NatCert :=
  .branch 95 t_Table2_c35_90 t_Table2_c35_95

private theorem ok_Table2_c35_96 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b4ca0a28c0491880090000200b022188 9 t_Table2_c35_96 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b4c8000000411880090000200b022188)
    (m2 := 0x94c8000000411880010000200b022188)
    (m3 := 0x94c80000004118800100000009000108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_90 ok_Table2_c35_95

private def t_Table2_c35_97 : NatCert :=
  (.leaf [
    0x7165476b041f19251b0473694b03044c625e03223e3803807a767c04,
    0x53770d035f3b6311047d837f03])

private theorem ok_Table2_c35_97 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca0a2cc0081880490000248a022008 9 t_Table2_c35_97 = true := by
  decide

private def t_Table2_c35_98 : NatCert :=
  (.leaf [0x0d530226381403443e5a03111b026963030325076b030e6e027c01])

private theorem ok_Table2_c35_98 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10004a08040800104100006008126088 8 t_Table2_c35_98 = true := by
  decide

private def t_Table2_c35_99 : NatCert :=
  (.leaf [0x5f691153047165476b0473637f1b040d19070304445a3e030e6e027d7c02, 0x14382603771f253b04])

private theorem ok_Table2_c35_99 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb08a4a2884080090490000608a126088 9 t_Table2_c35_99 = true := by
  decide

private def t_Table2_c35_100 : NatCert :=
  .branch 131 t_Table2_c35_98 t_Table2_c35_99

private theorem ok_Table2_c35_100 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b08a4a2884080090490000608a126088 9 t_Table2_c35_100 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10004a2884080090490000608a126088)
    (m2 := 0x10004a0804080090490000608a126088)
    (m3 := 0x10004a0804080010410000608a126088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_98 ok_Table2_c35_99

private def t_Table2_c35_101 : NatCert :=
  (.leaf [0x6244683e04807a5638044a26506e04631b02694b02763002256b027f8302])

private theorem ok_Table2_c35_101 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x984404b0c00410c104101006008000000 8 t_Table2_c35_101 = true := by
  decide

private def t_Table2_c35_102 : NatCert :=
  (.leaf [0x2668446e045a5e3036047a807c7604631b02694b02256b027f8302, 0x623e5014044a56382204])

private theorem ok_Table2_c35_102 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x994404b0c44410c104141006408100000 9 t_Table2_c35_102 = true := by
  decide

private def t_Table2_c35_103 : NatCert :=
  .branch 24 t_Table2_c35_101 t_Table2_c35_102

private theorem ok_Table2_c35_103 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x994404b0c44410c104141006409100000 9 t_Table2_c35_103 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x994404b0c44410c104141006008000000)
    (m2 := 0x994404b0c44410c104101006008000000)
    (m3 := 0x994404b0c00410c104101006008000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_101 ok_Table2_c35_102

private def t_Table2_c35_104 : NatCert :=
  (.leaf [0x3e6822034a506e0e045a5e3630046311027a80767c043b776503694b7303, 0x2644026256381404])

private theorem ok_Table2_c35_104 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114c8432c44410c104941004400124000 9 t_Table2_c35_104 = true := by
  decide

private def t_Table2_c35_105 : NatCert :=
  (.leaf [0x7a383e2204504a0e6e045e3618035a7630037c7d027725070371831f4704, 0x2614025644806204])

private theorem ok_Table2_c35_105 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x934c24004444104904141006481104080 9 t_Table2_c35_105 = true := by
  decide

private def t_Table2_c35_106 : NatCert :=
  (.leaf [0x253b02504a223e044468266e045e367c1804637f1b035a7630034b0302, 0x386280037a140e5604])

private theorem ok_Table2_c35_106 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19440410c44410c104941006409104008 9 t_Table2_c35_106 = true := by
  decide

private def t_Table2_c35_107 : NatCert :=
  (.leaf [0x185e020e56027c76027a803e037f1b0273030253016b01])

private theorem ok_Table2_c35_107 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194480800404800004000000009004008 8 t_Table2_c35_107 = true := by
  decide

private def t_Table2_c35_108 : NatCert :=
  (.leaf [0x7a566803803e623804444a506e047f1b0276300273030253016b01])

private theorem ok_Table2_c35_108 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x184484904004904104101000008000008 8 t_Table2_c35_108 = true := by
  decide

private def t_Table2_c35_109 : NatCert :=
  (.leaf [0x5062446e04683e4a22045a5e3036047a807c76047f1b027303026b015301, 0x38560e1404])

private theorem ok_Table2_c35_109 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194484904444904104141000408104008 9 t_Table2_c35_109 = true := by
  decide

private def t_Table2_c35_110 : NatCert :=
  .branch 24 t_Table2_c35_108 t_Table2_c35_109

private theorem ok_Table2_c35_110 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194484904444904104141000409104008 9 t_Table2_c35_110 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194484904444904104141000008000008)
    (m2 := 0x194484904444904104101000008000008)
    (m3 := 0x194484904004904104101000008000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_108 ok_Table2_c35_109

private def t_Table2_c35_111 : NatCert :=
  .branch 38 t_Table2_c35_107 t_Table2_c35_110

private theorem ok_Table2_c35_111 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194484904444904104141004409104008 9 t_Table2_c35_111 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194484904444904104000000009004008)
    (m2 := 0x194484904404800004000000009004008)
    (m3 := 0x194480800404800004000000009004008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_107 ok_Table2_c35_110

private def t_Table2_c35_112 : NatCert :=
  (.leaf [0x777d1153041f654783045f076b035e18027a807c7604637f1b03734b0303, 0x0e56023e01])

private theorem ok_Table2_c35_112 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4c80828c04808804000000089024088 9 t_Table2_c35_112 = true := by
  decide

private def t_Table2_c35_113 : NatCert :=
  (.leaf [0x777d115304654783035f25076b0418011f7f1b03734b03035a363003, 0x6362024a4402])

private theorem ok_Table2_c35_113 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a088082c84080c900041002089020088 9 t_Table2_c35_113 = true := by
  decide

private def t_Table2_c35_114 : NatCert :=
  (.leaf [0x1f6547830468015f25076b04637f1b035e36187c04763002734b0303, 0x803802777d115304])

private theorem ok_Table2_c35_114 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0c80928c00808800141002089020088 9 t_Table2_c35_114 = true := by
  decide

private def t_Table2_c35_115 : NatCert :=
  (.leaf [
    0x4a3e2268045f25076b04637f1b035e18367c04765a3003734b0303,
    0x806e624404777d1153041f654783045638140e04])

private theorem ok_Table2_c35_115 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0c8492cc4480c904141002489124088 10 t_Table2_c35_115 = true := by
  decide

private def t_Table2_c35_116 : NatCert :=
  .branch 80 t_Table2_c35_114 t_Table2_c35_115

private theorem ok_Table2_c35_116 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0c8492cc4490c904141002489124088 10 t_Table2_c35_116 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0c84928c00808800141002489124088)
    (m2 := 0x9b0c80928c00808800141002089124088)
    (m3 := 0x9b0c80928c00808800141002089020088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_114 ok_Table2_c35_115

private def t_Table2_c35_117 : NatCert :=
  .branch 122 t_Table2_c35_113 t_Table2_c35_116

private theorem ok_Table2_c35_117 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4c8492cc4490c904141002489124088 10 t_Table2_c35_117 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a088082cc4490c904141002489124088)
    (m2 := 0x8a088082c84080c904141002489124088)
    (m3 := 0x8a088082c84080c900041002089124088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_113 ok_Table2_c35_116

private def t_Table2_c35_118 : NatCert :=
  .branch 38 t_Table2_c35_112 t_Table2_c35_117

private theorem ok_Table2_c35_118 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4c8492cc4490c904141006489124088 10 t_Table2_c35_118 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4c8492cc4490c904000000089024088)
    (m2 := 0x9b4c8492cc04808804000000089024088)
    (m3 := 0x9b4c80828c04808804000000089024088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_112 ok_Table2_c35_117

private def t_Table2_c35_119 : NatCert :=
  .branch 59 t_Table2_c35_111 t_Table2_c35_118

private theorem ok_Table2_c35_119 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4c8492cc4490c904941006489124088 10 t_Table2_c35_119 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4c8492cc44904104141006489124088)
    (m2 := 0x9b4c84904444904104141004409104008)
    (m3 := 0x194484904444904104141004409104008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_111 ok_Table2_c35_118

private def t_Table2_c35_120 : NatCert :=
  .branch 113 t_Table2_c35_106 t_Table2_c35_119

private theorem ok_Table2_c35_120 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca492cc4490c904941006489124088 10 t_Table2_c35_120 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19440410c44490c904941006489124088)
    (m2 := 0x19440410c44410c104941006489124088)
    (m3 := 0x19440410c44410c104941006409124088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_106 ok_Table2_c35_119

private def t_Table2_c35_121 : NatCert :=
  .branch 105 t_Table2_c35_105 t_Table2_c35_120

private theorem ok_Table2_c35_121 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4490c904941006489124088 10 t_Table2_c35_121 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4c2400444490c904941006489124088)
    (m2 := 0x934c24004444104904141006489124088)
    (m3 := 0x934c24004444104904141006481104088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_105 ok_Table2_c35_120

private def t_Table2_c35_122 : NatCert :=
  .branch 25 t_Table2_c35_104 t_Table2_c35_121

private theorem ok_Table2_c35_122 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4490c90494100648b124088 10 t_Table2_c35_122 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cc4490c904941004400124008)
    (m2 := 0x9b4ca4b2cc4490c104941004400124000)
    (m3 := 0x9b4c8432c44410c104941004400124000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_104 ok_Table2_c35_121

private def t_Table2_c35_123 : NatCert :=
  .branch 13 t_Table2_c35_103 t_Table2_c35_122

private theorem ok_Table2_c35_123 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4490c90494100648b126088 10 t_Table2_c35_123 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cc4490c904941006409100000)
    (m2 := 0x9b4ca4b2cc4490c904141006409100000)
    (m3 := 0x9b4ca4b0c44410c104141006409100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_103 ok_Table2_c35_122

private def t_Table2_c35_124 : NatCert :=
  .branch 76 t_Table2_c35_100 t_Table2_c35_123

private theorem ok_Table2_c35_124 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4491c90494100648b126088 10 t_Table2_c35_124 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2c84080090494100648b126088)
    (m2 := 0x8b08a4a2884080090490000608a126088)
    (m3 := 0x8b08a4a2884080090490000608a126088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_100 ok_Table2_c35_123

private def t_Table2_c35_125 : NatCert :=
  .branch 8 t_Table2_c35_97 t_Table2_c35_124

private theorem ok_Table2_c35_125 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4491c90494100648b126188 10 t_Table2_c35_125 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cc4491c90494100648a022008)
    (m2 := 0x9b4ca4b2cc4491c90490000248a022008)
    (m3 := 0x9b4ca4b2cc0081880490000248a022008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_97 ok_Table2_c35_124

private def t_Table2_c35_126 : NatCert :=
  .branch 32 t_Table2_c35_96 t_Table2_c35_125

private theorem ok_Table2_c35_126 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4491c90494100658b126188 10 t_Table2_c35_126 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cc4491c90494000200b022188)
    (m2 := 0x9b4ca4b2cc4491880090000200b022188)
    (m3 := 0x9b4ca0a28c0491880090000200b022188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_96 ok_Table2_c35_125

private def t_Table2_c35_127 : NatCert :=
  .branch 84 t_Table2_c35_89 t_Table2_c35_126

private theorem ok_Table2_c35_127 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc4591c90494100658b126188 10 t_Table2_c35_127 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2c80001880494100658b126188)
    (m2 := 0x9a4ca4b2c80001880080000248b126188)
    (m3 := 0x9a4ca4b2c80001880080000248a122188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_89 ok_Table2_c35_126

private def t_Table2_c35_128 : NatCert :=
  .branch 89 t_Table2_c35_86 t_Table2_c35_127

private theorem ok_Table2_c35_128 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc6591c90494100658b126188 10 t_Table2_c35_128 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca410440511c10494100658b126188)
    (m2 := 0x1944a410440511c10414100458b126188)
    (m3 := 0x1944a410440511c10414100450b106108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_86 ok_Table2_c35_127

private def t_Table2_c35_129 : NatCert :=
  .branch 65 t_Table2_c35_83 t_Table2_c35_128

private theorem ok_Table2_c35_129 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cc6591c92494100658b126188 10 t_Table2_c35_129 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cc6511410414100658b126188)
    (m2 := 0x9b4ca410c465114104141004589124188)
    (m3 := 0x194ca410c465114104141004589124108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_83 ok_Table2_c35_128

private def t_Table2_c35_130 : NatCert :=
  .branch 92 t_Table2_c35_68 t_Table2_c35_129

private theorem ok_Table2_c35_130 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cd6591c92494100658b126188 10 t_Table2_c35_130 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca0a2882180892494100658b126188)
    (m2 := 0x8b0ca0a2882180892084100658b126188)
    (m3 := 0x8b0ca0a2882180892084100608b022188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_68 ok_Table2_c35_129

private def t_Table2_c35_131 : NatCert :=
  .branch 43 t_Table2_c35_63 t_Table2_c35_130

private theorem ok_Table2_c35_131 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cd6591c92494108658b126188 10 t_Table2_c35_131 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cd6591c924141004501126188)
    (m2 := 0x9b4ca4b2c54511c104141004501124100)
    (m3 := 0x194c04b0c54511c104141004501124100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_63 ok_Table2_c35_130

private def t_Table2_c35_132 : NatCert :=
  .branch 64 t_Table2_c35_56 t_Table2_c35_131

private theorem ok_Table2_c35_132 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4ca4b2cd6591c93494108658b126188 10 t_Table2_c35_132 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4ca4b2cd6580880090008658b126188)
    (m2 := 0x9b4ca0a2c86180880090008618a126188)
    (m3 := 0x9a0ca0a2c86180880090008618a126188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_56 ok_Table2_c35_131

private def t_Table2_c35_133 : NatCert :=
  .branch 116 t_Table2_c35_47 t_Table2_c35_132

private theorem ok_Table2_c35_133 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4da4b2cd6591c93494108658b126188 10 t_Table2_c35_133 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0820a28d6591c93494108658b126188)
    (m2 := 0x8b0820a2896180892494108658b126188)
    (m3 := 0x8b0820a2896180892484108218b126188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_47 ok_Table2_c35_132

private def t_Table2_c35_134 : NatCert :=
  .branch 120 t_Table2_c35_34 t_Table2_c35_133

private theorem ok_Table2_c35_134 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5da4b2cd6591c93494108658b126188 10 t_Table2_c35_134 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a00a0a2cd6591c93494108658b126188)
    (m2 := 0x9a00a0a28c2481883494108658b126188)
    (m3 := 0x9a00a0a28c2481883090008248b126188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_34 ok_Table2_c35_133

private def t_Table2_c35_135 : NatCert :=
  .branch 114 t_Table2_c35_33 t_Table2_c35_134

private theorem ok_Table2_c35_135 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5de4b2cd6591c93494108658b126188 10 t_Table2_c35_135 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a4800a28d6591c93494108658b126188)
    (m2 := 0x9a4800a28c6091883094108658b126188)
    (m3 := 0x9a4800a28c6091883080008648b126188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_33 ok_Table2_c35_134

private def t_Table2_c35_136 : NatCert :=
  .branch 19 t_Table2_c35_30 t_Table2_c35_135

private theorem ok_Table2_c35_136 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5de4b2cd6591c93494108658b1a6188 10 t_Table2_c35_136 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b5de4b2cd6591c934941084509004100)
    (m2 := 0x9b5de4b2cd6591c114141084509004100)
    (m3 := 0x9b5de430cd4591c114141084509004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_30 ok_Table2_c35_135

private def t_Table2_c35_137 : NatCert :=
  .branch 44 t_Table2_c35_21 t_Table2_c35_136

private theorem ok_Table2_c35_137 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5de4b2cd6591c93494118658b1a6188 10 t_Table2_c35_137 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b5de4b2cd6591c93080000208b1a6188)
    (m2 := 0x9b5de4b2cd2081893080000208b1a2088)
    (m3 := 0x9b1ca0a2cd2081893080000208b1a2088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_21 ok_Table2_c35_136

private def t_Table2_c35_138 : NatCert :=
  .branch 26 t_Table2_c35_8 t_Table2_c35_137

private theorem ok_Table2_c35_138 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5de4b2cd6591c93494118658f1a6188 10 t_Table2_c35_138 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b5de4b2cd6591c9349410824800a2088)
    (m2 := 0x9b5de4b2cd6591c8308000824800a2088)
    (m3 := 0x9b5da4a28c6091c8308000824800a2088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c35_8 ok_Table2_c35_137

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_35`. -/
theorem Table2_132_chunk_35 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5de4b2cd6591c93494118658f1a6188 10 c = true :=
  ⟨t_Table2_c35_138, ok_Table2_c35_138⟩

end ForbiddenDifferences
