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
# Branch-and-Bound Certificates for Table2 (Part 20)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c44_0 : NatCert :=
  (.leaf [0x3001206e26031f83025e1802787c76031d590703])

private theorem ok_Table2_c44_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8114040004200000000010041a1000080 8 t_Table2_c44_0 = true := by
  decide

private def t_Table2_c44_1 : NatCert :=
  (.leaf [0x3026021f2f026367026e5e027c760278203e036d4f02])

private theorem ok_Table2_c44_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11406088400080004001804180000000 8 t_Table2_c44_1 = true := by
  decide

private def t_Table2_c44_2 : NatCert :=
  (.leaf [0x2f11230504295d817b041f67026e26027c5e180330760278203e03, 0x0b631d03])

private theorem ok_Table2_c44_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x2194040886000000040018249a1020820 8 t_Table2_c44_2 = true := by
  decide

private def t_Table2_c44_3 : NatCert :=
  (.leaf [0x11234b05045d29817b04836d1f67046e26027c5e180330760278203e03, 0x1d516345040b2f075904])

private theorem ok_Table2_c44_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa194060886202082040018249a10208a0 9 t_Table2_c44_3 = true := by
  decide

private def t_Table2_c44_4 : NatCert :=
  .branch 79 t_Table2_c44_2 t_Table2_c44_3

private theorem ok_Table2_c44_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa194060886202882040018249a10208a0 9 t_Table2_c44_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa194060886000000040018249a10208a0)
    (m2 := 0x2194040886000000040018249a10208a0)
    (m3 := 0x2194040886000000040018249a1020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_2 ok_Table2_c44_3

private def t_Table2_c44_5 : NatCert :=
  .branch 23 t_Table2_c44_1 t_Table2_c44_4

private theorem ok_Table2_c44_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa194060886202882040018249a18208a0 9 t_Table2_c44_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa19406088620288204001804180000000)
    (m2 := 0xa19406088620280004001804180000000)
    (m3 := 0xa19406088400080004001804180000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_1 ok_Table2_c44_4

private def t_Table2_c44_6 : NatCert :=
  .branch 63 t_Table2_c44_0 t_Table2_c44_5

private theorem ok_Table2_c44_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa1940608862028820c0018249a18208a0 9 t_Table2_c44_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa194060886200000000010249a18208a0)
    (m2 := 0xa194040004200000000010041a10000a0)
    (m3 := 0x8114040004200000000010041a1000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_0 ok_Table2_c44_5

private def t_Table2_c44_7 : NatCert :=
  (.leaf [0x571d454b0411230507043f290b7b04676d1f83042f300276800220726803, 0x5d81635904])

private theorem ok_Table2_c44_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb084421882280082080018209a00208a0 8 t_Table2_c44_7 = true := by
  decide

private def t_Table2_c44_8 : NatCert :=
  (.leaf [
    0x11230507043f290b2f04676d831f043072201a047c807603685e02,
    0x7b17025d816359041d57454b04])

private theorem ok_Table2_c44_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb184421886280082080018209a48208a0 9 t_Table2_c44_8 = true := by
  decide

private def t_Table2_c44_9 : NatCert :=
  .branch 24 t_Table2_c44_7 t_Table2_c44_8

private theorem ok_Table2_c44_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb184421886280082080018209a58208a0 9 t_Table2_c44_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb184421886280082080018209a00208a0)
    (m2 := 0xb184421886280082080018209a00208a0)
    (m3 := 0xb184421882280082080018209a00208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_7 ok_Table2_c44_8

private def t_Table2_c44_10 : NatCert :=
  (.leaf [0x4c5e400367016d834f03222c021a800251177b03])

private theorem ok_Table2_c44_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x908002080400290010000100404800000 8 t_Table2_c44_10 = true := by
  decide

private def t_Table2_c44_11 : NatCert :=
  (.leaf [0x5a143203180e54037c80760351177b036d834f03])

private theorem ok_Table2_c44_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x918402000041280000004000001904000 8 t_Table2_c44_11 = true := by
  decide

private def t_Table2_c44_12 : NatCert :=
  (.leaf [0x74405e4c047a7c7603177b02514f026d836703180802])

private theorem ok_Table2_c44_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x81c502080400290010000000001800100 8 t_Table2_c44_12 = true := by
  decide

private def t_Table2_c44_13 : NatCert :=
  (.leaf [0x541a44031817023e5a5c037c7b025167026d834f03])

private theorem ok_Table2_c44_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x818002080141280104000000005800000 8 t_Table2_c44_13 = true := by
  decide

private def t_Table2_c44_14 : NatCert :=
  (.leaf [0x5a44320804725c0e6e041a266214042218405e04804c760367016d834f03, 0x2c543e4a04])

private theorem ok_Table2_c44_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x900446084541094114004104405104100 8 t_Table2_c44_14 = true := by
  decide

private def t_Table2_c44_15 : NatCert :=
  (.leaf [
    0x6e32080e045c141a62045e4c4022047a807c7604181702514f02836d6703,
    0x3e4a722c042644545a04])

private theorem ok_Table2_c44_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x914446084541294114004104405904100 9 t_Table2_c44_15 = true := by
  decide

private def t_Table2_c44_16 : NatCert :=
  .branch 123 t_Table2_c44_14 t_Table2_c44_15

private theorem ok_Table2_c44_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91c446084541294114004104405904100 9 t_Table2_c44_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x900446084541294114004104405904100)
    (m2 := 0x900446084541094114004104405904100)
    (m3 := 0x900446084541094114004104405904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_14 ok_Table2_c44_15

private def t_Table2_c44_17 : NatCert :=
  .branch 116 t_Table2_c44_13 t_Table2_c44_16

private theorem ok_Table2_c44_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91c546084541294114004104405904100 9 t_Table2_c44_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x818002080541294114004104405904100)
    (m2 := 0x818002080141280104004104405904100)
    (m3 := 0x818002080141280104000000005904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_13 ok_Table2_c44_16

private def t_Table2_c44_18 : NatCert :=
  .branch 32 t_Table2_c44_12 t_Table2_c44_17

private theorem ok_Table2_c44_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91c546084541294114004104505904100 9 t_Table2_c44_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x91c546084541294114000000001800100)
    (m2 := 0x91c546084540290010000000001800100)
    (m3 := 0x91c502080400290010000000001800100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_12 ok_Table2_c44_17

private def t_Table2_c44_19 : NatCert :=
  .branch 104 t_Table2_c44_11 t_Table2_c44_18

private theorem ok_Table2_c44_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91c546184541294114004104505904100 9 t_Table2_c44_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x918402000041294114004104505904100)
    (m2 := 0x918402000041280000004104505904100)
    (m3 := 0x918402000041280000004000001904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_11 ok_Table2_c44_18

private def t_Table2_c44_20 : NatCert :=
  .branch 120 t_Table2_c44_10 t_Table2_c44_19

private theorem ok_Table2_c44_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91d546184541294114004104505904100 9 t_Table2_c44_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x908002084541294114004104505904100)
    (m2 := 0x908002080400290014004104505904100)
    (m3 := 0x908002080400290010000100405904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_10 ok_Table2_c44_19

private def t_Table2_c44_21 : NatCert :=
  (.leaf [0x23114b05045729817b0459074f036d83671f0422405e034c80022c1a02, 0x3f175d51041d0b634504])

private theorem ok_Table2_c44_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb08002088628298218000120ca48208a0 9 t_Table2_c44_21 = true := by
  decide

private def t_Table2_c44_22 : NatCert :=
  (.leaf [0x3001082c740357630226544403671f02767c026d4f02])

private theorem ok_Table2_c44_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10502088009080100001104080000100 8 t_Table2_c44_22 = true := by
  decide

private def t_Table2_c44_23 : NatCert :=
  (.leaf [0x082c302604670107230503831f59035418027476027c7b02])

private theorem ok_Table2_c44_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8185000800210000000011048810001a0 8 t_Table2_c44_23 = true := by
  decide

private def t_Table2_c44_24 : NatCert :=
  (.leaf [0x11230705043f514b4f0483676d1f0408302c037c180254264403747602, 0x1d0b63590457297b8104])

private theorem ok_Table2_c44_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa185020880292881080011248a10209a0 9 t_Table2_c44_24 = true := by
  decide

private def t_Table2_c44_25 : NatCert :=
  .branch 69 t_Table2_c44_23 t_Table2_c44_24

private theorem ok_Table2_c44_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa185020880292883080011248a10209a0 9 t_Table2_c44_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa185020880210000000011248a10209a0)
    (m2 := 0xa185000800210000000011048810009a0)
    (m3 := 0x8185000800210000000011048810001a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_23 ok_Table2_c44_24

private def t_Table2_c44_26 : NatCert :=
  .branch 23 t_Table2_c44_22 t_Table2_c44_25

private theorem ok_Table2_c44_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa185020880292883080011248a18209a0 9 t_Table2_c44_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa18502088029288308001104080000100)
    (m2 := 0xa18502088029280100001104080000100)
    (m3 := 0xa18502088009080100001104080000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_22 ok_Table2_c44_25

private def t_Table2_c44_27 : NatCert :=
  (.leaf [0x7a7c7680044c185e03831f02720e0257011d590703])

private theorem ok_Table2_c44_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9144400004280100000000000a1004080 8 t_Table2_c44_27 = true := by
  decide

private def t_Table2_c44_28 : NatCert :=
  (.leaf [0x7c76024c405e037a803e03576302671f02720e026d4f02])

private theorem ok_Table2_c44_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114442088408090014000000080004000 8 t_Table2_c44_28 = true := by
  decide

private def t_Table2_c44_29 : NatCert :=
  (.leaf [0x7b015d298163047c405e18045751454b044c76027a803e03720e021f8302])

private theorem ok_Table2_c44_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c440008608218214000020081004000 8 t_Table2_c44_29 = true := by
  decide

private def t_Table2_c44_30 : NatCert :=
  (.leaf [
    0x57112305046d83671f0451454b4f047c405e18044c76027a803e03720e02,
    0x1d630b59045d29817b04])

private theorem ok_Table2_c44_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c4420886282982140000208a1024820 9 t_Table2_c44_30 = true := by
  decide

private def t_Table2_c44_31 : NatCert :=
  .branch 7 t_Table2_c44_29 t_Table2_c44_30

private theorem ok_Table2_c44_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c4420886282982140000208a10248a0 9 t_Table2_c44_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c4420886282982140000208a1004000)
    (m2 := 0xb1c442088628298214000020081004000)
    (m3 := 0xb1c442088608218214000020081004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_29 ok_Table2_c44_30

private def t_Table2_c44_32 : NatCert :=
  .branch 23 t_Table2_c44_28 t_Table2_c44_31

private theorem ok_Table2_c44_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c4420886282982140000208a18248a0 9 t_Table2_c44_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c442088628298214000000080004000)
    (m2 := 0xb1c442088628290014000000080004000)
    (m3 := 0xb1c442088408090014000000080004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_28 ok_Table2_c44_31

private def t_Table2_c44_33 : NatCert :=
  .branch 63 t_Table2_c44_27 t_Table2_c44_32

private theorem ok_Table2_c44_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44208862829821c0000208a18248a0 9 t_Table2_c44_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c4420886280100000000208a18248a0)
    (m2 := 0xb1c4400004280100000000000a10040a0)
    (m3 := 0x9144400004280100000000000a1004080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_27 ok_Table2_c44_32

private def t_Table2_c44_34 : NatCert :=
  (.leaf [
    0x57297b8104205a30034b1123050454187c0359074f036d83671f04,
    0x3f175d5104450b1d63041a3e4403])

private theorem ok_Table2_c44_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa1800208826928830c0010209a58208a0 9 t_Table2_c44_34 = true := by
  decide

private def t_Table2_c44_35 : NatCert :=
  (.leaf [0x3f29817b047c5e4018045d574b6704178323050451456d4f047a4c7603, 0x6301070802110b591d04])

private theorem ok_Table2_c44_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa1c4020886282982180000208218209a0 9 t_Table2_c44_35 = true := by
  decide

private def t_Table2_c44_36 : NatCert :=
  (.leaf [0x2c5a305404405e4c22043e1a6214044f017a807c76046d671f03, 0x68724a440457630208320e6e04])

private theorem ok_Table2_c44_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11444618c449094114005100484104100 9 t_Table2_c44_36 = true := by
  decide

private def t_Table2_c44_37 : NatCert :=
  (.leaf [0x5a444a54041a726862045e4c1822047a80767c04080702831f02591d5703, 0x2c6e0e0314303203])

private theorem ok_Table2_c44_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9144441044690141000051004a5104180 9 t_Table2_c44_37 = true := by
  decide

private def t_Table2_c44_38 : NatCert :=
  (.leaf [0x5a3032140429510b7b0411234b0504807c760359074f036d831f03, 0x575d021d814563040e185403])

private theorem ok_Table2_c44_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb184020082692882000050208a11248a0 9 t_Table2_c44_38 = true := by
  decide

private def t_Table2_c44_39 : NatCert :=
  (.leaf [
    0x110b7b0359074f036d67831f04225e1840047a4c800314325a03,
    0x571d510363298145045d234b0504])

private theorem ok_Table2_c44_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb0c002088668298210004020ca11208a0 9 t_Table2_c44_39 = true := by
  decide

private def t_Table2_c44_40 : NatCert :=
  (.leaf [0x1d596381040818025a54300344620211070b0504514b454f04836d671f04, 0x575d2923044a01])

private theorem ok_Table2_c44_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa0000208c26928c3000010208a10209a0 9 t_Table2_c44_40 = true := by
  decide

private def t_Table2_c44_41 : NatCert :=
  (.leaf [0x322c6e0e044c1840220444085a4a04807c7603071102454f021d831f03, 0x3e6214031a305403])

private theorem ok_Table2_c44_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9104040040410943140051004a5124180 9 t_Table2_c44_41 = true := by
  decide

private def t_Table2_c44_42 : NatCert :=
  (.leaf [0x11234b050459074f036d83671f045e187c03086e0e034c307603, 0x1d015145630b045729817b04])

private theorem ok_Table2_c44_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa184060884282982000010208a10249a0 9 t_Table2_c44_42 = true := by
  decide

private def t_Table2_c44_43 : NatCert :=
  (.leaf [0x11817b0357292305044022025e4c620345514b4f04836d671f047c807603, 0x590b631d045401])

private theorem ok_Table2_c44_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840208c429298210000020ca0020820 9 t_Table2_c44_43 = true := by
  decide

private def t_Table2_c44_44 : NatCert :=
  (.leaf [0x5e30404c04544a5a030e1a1418042c322203807c76034f01070b02831f02, 0x6e624403])

private theorem ok_Table2_c44_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x910404004441094110005100485104880 9 t_Table2_c44_44 = true := by
  decide

private def t_Table2_c44_45 : NatCert :=
  (.leaf [0x6e320e2c045981025e187c4004801a621404636702456d4f03304c7603, 0x444a5a54040b01])

private theorem ok_Table2_c44_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31040608c461094310005100005104800 9 t_Table2_c44_45 = true := by
  decide

private def t_Table2_c44_46 : NatCert :=
  (.leaf [0x1d63298104301a14034a4c2203454b514f040b110705046d83671f04, 0x624402595a02320e2c6e04])

private theorem ok_Table2_c44_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa0000608c06029c3000051204a41248a0 9 t_Table2_c44_46 = true := by
  decide

private def t_Table2_c44_47 : NatCert :=
  (.leaf [
    0x185e40220451454b4f040b1107050481297b036d83671f04304c7603,
    0x591d63035a4a4454042c320e6e04801a621404])

private theorem ok_Table2_c44_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb0840608c46129c3100051204a51248a0 10 t_Table2_c44_47 = true := by
  decide

private def t_Table2_c44_48 : NatCert :=
  .branch 124 t_Table2_c44_46 t_Table2_c44_47

private theorem ok_Table2_c44_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c46129c3100051204a51248a0 10 t_Table2_c44_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa0000608c46129c3100051204a51248a0)
    (m2 := 0xa0000608c06029c3100051204a51248a0)
    (m3 := 0xa0000608c06029c3000051204a51248a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_46 ok_Table2_c44_47

private def t_Table2_c44_49 : NatCert :=
  .branch 35 t_Table2_c44_45 t_Table2_c44_48

private theorem ok_Table2_c44_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c46129c310005120ca51248a0 10 t_Table2_c44_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1840608c46129c3100051000051048a0)
    (m2 := 0xb1840608c461094310005100005104800)
    (m3 := 0xb1040608c461094310005100005104800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_45 ok_Table2_c44_48

private def t_Table2_c44_50 : NatCert :=
  .branch 87 t_Table2_c44_44 t_Table2_c44_49

private theorem ok_Table2_c44_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c46929c310005120ca51248a0 10 t_Table2_c44_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb18406004441094110005120ca51248a0)
    (m2 := 0x9104040044410941100051004a51248a0)
    (m3 := 0x910404004441094110005100485104880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_44 ok_Table2_c44_49

private def t_Table2_c44_51 : NatCert :=
  .branch 8 t_Table2_c44_43 t_Table2_c44_50

private theorem ok_Table2_c44_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c46929c310005120ca51249a0 10 t_Table2_c44_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1840608c46929c310005120ca0020820)
    (m2 := 0xb1840608c46929c310000020ca0020820)
    (m3 := 0xb1840608c429298210000020ca0020820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_43 ok_Table2_c44_50

private def t_Table2_c44_52 : NatCert :=
  .branch 62 t_Table2_c44_42 t_Table2_c44_51

private theorem ok_Table2_c44_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c46929c314005120ca51249a0 10 t_Table2_c44_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1840608c469298200001020ca51249a0)
    (m2 := 0xb184060884282982000010208a10249a0)
    (m3 := 0xa184060884282982000010208a10249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_42 ok_Table2_c44_51

private def t_Table2_c44_53 : NatCert :=
  .branch 93 t_Table2_c44_41 t_Table2_c44_52

private theorem ok_Table2_c44_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1840608c66929c314005120ca51249a0 10 t_Table2_c44_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb18404004041094314005120ca51249a0)
    (m2 := 0x910404004041094314005100ca51249a0)
    (m3 := 0x9104040040410943140051004a5124180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_41 ok_Table2_c44_52

private def t_Table2_c44_54 : NatCert :=
  .branch 122 t_Table2_c44_40 t_Table2_c44_53

private theorem ok_Table2_c44_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c40608c66929c314005120ca51249a0 10 t_Table2_c44_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa0000208c66929c314005120ca51249a0)
    (m2 := 0xa0000208c26928c314005120ca51249a0)
    (m3 := 0xa0000208c26928c3000010208a51249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_40 ok_Table2_c44_53

private def t_Table2_c44_55 : NatCert :=
  .branch 114 t_Table2_c44_39 t_Table2_c44_54

private theorem ok_Table2_c44_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44608c66929c314005120ca51249a0 10 t_Table2_c44_55 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb0c00208866929c314005120ca51249a0)
    (m2 := 0xb0c002088668298210005120ca51249a0)
    (m3 := 0xb0c002088668298210004020ca11249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_39 ok_Table2_c44_54

private def t_Table2_c44_56 : NatCert :=
  .branch 104 t_Table2_c44_38 t_Table2_c44_55

private theorem ok_Table2_c44_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44618c66929c314005120ca51249a0 10 t_Table2_c44_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1840200826929c314005120ca51249a0)
    (m2 := 0xb18402008269288200005120ca51249a0)
    (m3 := 0xb184020082692882000050208a11249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_38 ok_Table2_c44_55

private def t_Table2_c44_57 : NatCert :=
  .branch 63 t_Table2_c44_37 t_Table2_c44_56

private theorem ok_Table2_c44_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44618c66929c31c005120ca51249a0 10 t_Table2_c44_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c44618c669014100005120ca51249a0)
    (m2 := 0xb1c4441044690141000051004a51041a0)
    (m3 := 0x9144441044690141000051004a5104180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_37 ok_Table2_c44_56

private def t_Table2_c44_58 : NatCert :=
  .branch 23 t_Table2_c44_36 t_Table2_c44_57

private theorem ok_Table2_c44_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44618c66929c31c005120ca59249a0 10 t_Table2_c44_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c44618c66929c31c005100484104100)
    (m2 := 0xb1c44618c669294114005100484104100)
    (m3 := 0xb1c44618c449094114005100484104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_36 ok_Table2_c44_57

private def t_Table2_c44_59 : NatCert :=
  .branch 32 t_Table2_c44_35 t_Table2_c44_58

private theorem ok_Table2_c44_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c44618c66929c31c005120da59249a0 10 t_Table2_c44_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c44618c66929c31c0000208218209a0)
    (m2 := 0xb1c44618c6682982180000208218209a0)
    (m3 := 0xb1c4020886282982180000208218209a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_35 ok_Table2_c44_58

private def t_Table2_c44_60 : NatCert :=
  .branch 116 t_Table2_c44_34 t_Table2_c44_59

private theorem ok_Table2_c44_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c54618c66929c31c005120da59249a0 10 t_Table2_c44_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa1800208866929c31c005120da59249a0)
    (m2 := 0xa1800208826928830c005120da59249a0)
    (m3 := 0xa1800208826928830c0010209a59249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_34 ok_Table2_c44_59

private def t_Table2_c44_61 : NatCert :=
  .branch 38 t_Table2_c44_33 t_Table2_c44_60

private theorem ok_Table2_c44_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c54618c66929c31c005124da59249a0 10 t_Table2_c44_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c54618c66929c31c0000208a18249a0)
    (m2 := 0xb1c54618c62829821c0000208a18248a0)
    (m3 := 0xb1c44208862829821c0000208a18248a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_33 ok_Table2_c44_60

private def t_Table2_c44_62 : NatCert :=
  .branch 92 t_Table2_c44_26 t_Table2_c44_61

private theorem ok_Table2_c44_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1c54618c76929c31c005124da59249a0 10 t_Table2_c44_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1c54208802928831c005124da59249a0)
    (m2 := 0xa18502088029288308001124da59249a0)
    (m3 := 0xa185020880292883080011248a18209a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_26 ok_Table2_c44_61

private def t_Table2_c44_63 : NatCert :=
  .branch 120 t_Table2_c44_21 t_Table2_c44_62

private theorem ok_Table2_c44_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1d54618c76929c31c005124da59249a0 10 t_Table2_c44_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb0800208c76929c31c005124da59249a0)
    (m2 := 0xb0800208862829821c005124da59249a0)
    (m3 := 0xb08002088628298218000120ca59249a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_21 ok_Table2_c44_62

private def t_Table2_c44_64 : NatCert :=
  .branch 47 t_Table2_c44_20 t_Table2_c44_63

private theorem ok_Table2_c44_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1d54618c76929c31c005924da59249a0 10 t_Table2_c44_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1d54618c76929c3140041045059249a0)
    (m2 := 0xb1d546184541294114004104505904100)
    (m3 := 0x91d546184541294114004104505904100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_20 ok_Table2_c44_63

private def t_Table2_c44_65 : NatCert :=
  .branch 80 t_Table2_c44_9 t_Table2_c44_64

private theorem ok_Table2_c44_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1d54618c76939c31c005924da59249a0 10 t_Table2_c44_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1d546188628008208005924da59249a0)
    (m2 := 0xb184421886280082080018209a59249a0)
    (m3 := 0xb184421886280082080018209a58208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_9 ok_Table2_c44_64

private def t_Table2_c44_66 : NatCert :=
  .branch 86 t_Table2_c44_6 t_Table2_c44_65

private theorem ok_Table2_c44_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1d54618c76d39c31c005924da59249a0 10 t_Table2_c44_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb1d54608862028821c005924da59249a0)
    (m2 := 0xa1940608862028820c0018249a59249a0)
    (m3 := 0xa1940608862028820c0018249a18208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c44_6 ok_Table2_c44_65

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_44`. -/
theorem Table2_132_chunk_44 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb1d54618c76d39c31c005924da59249a0 10 c = true :=
  ⟨t_Table2_c44_66, ok_Table2_c44_66⟩

private def t_Table2_c45_0 : NatCert :=
  (.leaf [
    0x596b3107046157090f047f80027a5c0e56044c5e18037c727603,
    0x191f0d035f1d7d83047165475304])

private theorem ok_Table2_c45_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4460822d2c8108000020000a300e280 9 t_Table2_c45_0 = true := by
  decide

private def t_Table2_c45_1 : NatCert :=
  (.leaf [0x5f7d0d53047147658304591d6b07041f617f0f04783076033125092704, 0x1901206e025e367c1804])

private theorem ok_Table2_c45_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b1424822c2080080004300a1a300a280 9 t_Table2_c45_1 = true := by
  decide

private def t_Table2_c45_2 : NatCert :=
  (.leaf [0x0d471953045f716b07040f570225610927047f8002224c5e03381a2c03, 0x651f3103591d7d8304])

private theorem ok_Table2_c45_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a0020822c2881080010210a4a600a280 9 t_Table2_c45_2 = true := by
  decide

private def t_Table2_c45_3 : NatCert :=
  (.leaf [0x5e7c1803195f6b07047183651f041a68620372544a034c7602252702, 0x7d0d02])

private theorem ok_Table2_c45_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830460924c0101400000000a087002080 8 t_Table2_c45_3 = true := by
  decide

private def t_Table2_c45_4 : NatCert :=
  (.leaf [
    0x1d596b0704191f7f0f0454185e03621a0261250927044c684a03727c7603,
    0x5f7d0d53047147658304])

private theorem ok_Table2_c45_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0460926c2181480000000a0a700a280 9 t_Table2_c45_4 = true := by
  decide

private def t_Table2_c45_5 : NatCert :=
  .branch 87 t_Table2_c45_3 t_Table2_c45_4

private theorem ok_Table2_c45_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0460926c2981480000000a0a700a280 9 t_Table2_c45_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0460924c0101400000000a0a700a280)
    (m2 := 0x830460924c0101400000000a0a700a280)
    (m3 := 0x830460924c0101400000000a087002080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_3 ok_Table2_c45_4

private def t_Table2_c45_6 : NatCert :=
  (.leaf [0x5f316b07047f0f57032561092704185e4c2204505a027a148003, 0x191f02591d7d83040d47655304])

private theorem ok_Table2_c45_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a4000822c6891080000200a4a310a280 9 t_Table2_c45_6 = true := by
  decide

private def t_Table2_c45_7 : NatCert :=
  (.leaf [
    0x504a4c22045f1d6b07041f47658304617f0f57047c76023125092704,
    0x717d0d5304595a02745e6e03])

private theorem ok_Table2_c45_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0524822c6891480000200a4a000a280 9 t_Table2_c45_7 = true := by
  decide

private def t_Table2_c45_8 : NatCert :=
  (.leaf [0x300144015a205c0354367c036501312702595702])

private theorem ok_Table2_c45_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000020169000100043008100000000 8 t_Table2_c45_8 = true := by
  decide

private def t_Table2_c45_9 : NatCert :=
  (.leaf [0x5a303608045c386214044c685e22047a80767c046501595702312702, 0x202c6e0e044a50544404])

private theorem ok_Table2_c45_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114404124569114100143108500104100 9 t_Table2_c45_9 = true := by
  decide

private def t_Table2_c45_10 : NatCert :=
  .branch 116 t_Table2_c45_8 t_Table2_c45_9

private theorem ok_Table2_c45_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114504124569114100143108500104100 9 t_Table2_c45_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10000020569114100143108500104100)
    (m2 := 0x10000020169000100143108500104100)
    (m3 := 0x10000020169000100043008100104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_8 ok_Table2_c45_9

private def t_Table2_c45_11 : NatCert :=
  (.leaf [0x74014c2218030e145c03362c30037a767c030f1f09037f2702574702])

private theorem ok_Table2_c45_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9450000010801080004110848110c200 8 t_Table2_c45_11 = true := by
  decide

private def t_Table2_c45_12 : NatCert :=
  (.leaf [
    0x20686e62044a5c38220408145a30043618547c04091f0f035747027f2702,
    0x742c0e50047a80764c04])

private theorem ok_Table2_c45_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19450410414911480014110858110c300 9 t_Table2_c45_12 = true := by
  decide

private def t_Table2_c45_13 : NatCert :=
  .branch 68 t_Table2_c45_11 t_Table2_c45_12

private theorem ok_Table2_c45_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19450410414911490014110858110c300 9 t_Table2_c45_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19450410414801080004110858110c300)
    (m2 := 0x19450000010801080004110848110c300)
    (m3 := 0x9450000010801080004110848110c200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_11 ok_Table2_c45_12

private def t_Table2_c45_14 : NatCert :=
  (.leaf [0x65471d83046109570f04317f27034c5e18030850027c76027a743803, 0x59256b07047d710d5304])

private theorem ok_Table2_c45_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b452082242891080010200a02100a380 9 t_Table2_c45_14 = true := by
  decide

private def t_Table2_c45_15 : NatCert :=
  (.leaf [0x6244025a54363004591d6b07041f65478304617f0f57043125092704, 0x4a01717d0d5304081802])

private theorem ok_Table2_c45_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a002082606980490004300a0a100a380 9 t_Table2_c45_15 = true := by
  decide

private def t_Table2_c45_16 : NatCert :=
  (.leaf [0x0e6e02743822031d6b07031f65478304617f0f5704807c023125092704, 0x62684c03717d0d5304])

private theorem ok_Table2_c45_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b012492600881080010200a4a000e280 9 t_Table2_c45_16 = true := by
  decide

private def t_Table2_c45_17 : NatCert :=
  (.leaf [0x18013630027c7d025444026b07025c0157012701])

private theorem ok_Table2_c45_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30000800109000100041008001000080 8 t_Table2_c45_17 = true := by
  decide

private def t_Table2_c45_18 : NatCert :=
  (.leaf [0x62014c5c5e2204385402807c76037d6b0227015701])

private theorem ok_Table2_c45_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130400804509010000100008400000000 8 t_Table2_c45_18 = true := by
  decide

private def t_Table2_c45_19 : NatCert :=
  (.leaf [0x68015e18024c3076036e50027c7d026b070257012701])

private theorem ok_Table2_c45_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30404900408110000001008001000080 8 t_Table2_c45_19 = true := by
  decide

private def t_Table2_c45_20 : NatCert :=
  (.leaf [0x18545e36046e628044045c0e5014044c3076037c7d026b070227015701, 0x2c4a682204])

private theorem ok_Table2_c45_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130404904509114100041108401104080 9 t_Table2_c45_20 = true := by
  decide

private def t_Table2_c45_21 : NatCert :=
  .branch 56 t_Table2_c45_19 t_Table2_c45_20

private theorem ok_Table2_c45_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130404904509114100141108401104080 9 t_Table2_c45_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x130404904509110000001008401104080)
    (m2 := 0x130404900408110000001008001000080)
    (m3 := 0x30404900408110000001008001000080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_19 ok_Table2_c45_20

private def t_Table2_c45_22 : NatCert :=
  .branch 8 t_Table2_c45_18 t_Table2_c45_21

private theorem ok_Table2_c45_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130404904509114100141108401104180 9 t_Table2_c45_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x130404904509114100141108400000000)
    (m2 := 0x130404904509114100100008400000000)
    (m3 := 0x130404904509010000100008400000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_18 ok_Table2_c45_21

private def t_Table2_c45_23 : NatCert :=
  .branch 116 t_Table2_c45_17 t_Table2_c45_22

private theorem ok_Table2_c45_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x130504904509114100141108401104180 9 t_Table2_c45_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30000800509114100141108401104180)
    (m2 := 0x30000800109000100141108401104180)
    (m3 := 0x30000800109000100041008001104180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_17 ok_Table2_c45_22

private def t_Table2_c45_24 : NatCert :=
  (.leaf [0x3130024401717d0d53041d654783047f570f035436187c046125092704, 0x5c01596b0703])

private theorem ok_Table2_c45_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b002082212980090004300a02100a280 9 t_Table2_c45_24 = true := by
  decide

private def t_Table2_c45_25 : NatCert :=
  (.leaf [0x65530d71046201617f570f04312527035e5c4c2204385402807c7603, 0x7d6b0259471d8304])

private theorem ok_Table2_c45_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042082652981080010200a42000a000 9 t_Table2_c45_25 = true := by
  decide

private def t_Table2_c45_26 : NatCert :=
  (.leaf [0x6b71070359475753046125092704313002807c76034c5e220362684403, 0x1d65027d837f03])

private theorem ok_Table2_c45_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042092642881090000300a420000280 9 t_Table2_c45_26 = true := by
  decide

private def t_Table2_c45_27 : NatCert :=
  (.leaf [0x651d4783046b590703312509270461577f0f042c01446e02547c02381402, 0x717d0d5304])

private theorem ok_Table2_c45_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b002482202980090010210a02010a280 9 t_Table2_c45_27 = true := by
  decide

private def t_Table2_c45_28 : NatCert :=
  (.leaf [
    0x31596b07041d476583044a6e2c68047f570f036125092704307602,
    0x5c80380362445003717d0d5304])

private theorem ok_Table2_c45_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a042492612890490010310a02000a280 9 t_Table2_c45_28 = true := by
  decide

private def t_Table2_c45_29 : NatCert :=
  (.leaf [
    0x5e5c22680454302c3604386214037f570f036125092704807c7603,
    0x4a506e4404717d0d530431596b07041d47658304])

private theorem ok_Table2_c45_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042492652990490014310a42010a280 10 t_Table2_c45_29 = true := by
  decide

private def t_Table2_c45_30 : NatCert :=
  .branch 24 t_Table2_c45_28 t_Table2_c45_29

private theorem ok_Table2_c45_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042492652990490014310a42110a280 10 t_Table2_c45_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b042492652990490014310a02000a280)
    (m2 := 0x9b042492652990490010310a02000a280)
    (m3 := 0x9b042492612890490010310a02000a280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_28 ok_Table2_c45_29

private def t_Table2_c45_31 : NatCert :=
  .branch 76 t_Table2_c45_27 t_Table2_c45_30

private theorem ok_Table2_c45_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042492652991490014310a42110a280 10 t_Table2_c45_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b042492602980090014310a42110a280)
    (m2 := 0x8b002482202980090010210a02010a280)
    (m3 := 0x8b002482202980090010210a02010a280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_27 ok_Table2_c45_30

private def t_Table2_c45_32 : NatCert :=
  .branch 14 t_Table2_c45_26 t_Table2_c45_31

private theorem ok_Table2_c45_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042492652991490014310a42110e280 10 t_Table2_c45_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b042492652991490014310a420000280)
    (m2 := 0x9b042492652991490000300a420000280)
    (m3 := 0x9b042492642881090000300a420000280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_26 ok_Table2_c45_31

private def t_Table2_c45_33 : NatCert :=
  .branch 8 t_Table2_c45_25 t_Table2_c45_32

private theorem ok_Table2_c45_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b042492652991490014310a42110e380 10 t_Table2_c45_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b042492652991490014310a42000a000)
    (m2 := 0x9b042492652991490010200a42000a000)
    (m3 := 0x9b042492652981080010200a42000a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_25 ok_Table2_c45_32

private def t_Table2_c45_34 : NatCert :=
  .branch 116 t_Table2_c45_24 t_Table2_c45_33

private theorem ok_Table2_c45_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b052492652991490014310a42110e380 10 t_Table2_c45_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b002082252991490014310a42110e380)
    (m2 := 0x8b002082212980090014310a42110e380)
    (m3 := 0x8b002082212980090004300a02110e380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_24 ok_Table2_c45_33

private def t_Table2_c45_35 : NatCert :=
  .branch 31 t_Table2_c45_23 t_Table2_c45_34

private theorem ok_Table2_c45_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b052492652991490014310a4a110e380 10 t_Table2_c45_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0524926529914900141108401104380)
    (m2 := 0x9b0524926529114100141108401104180)
    (m3 := 0x9b0504904509114100141108401104180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_23 ok_Table2_c45_34

private def t_Table2_c45_36 : NatCert :=
  .branch 90 t_Table2_c45_16 t_Table2_c45_35

private theorem ok_Table2_c45_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b052492656991490014310a4a110e380 10 t_Table2_c45_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b052492600881090014310a4a110e380)
    (m2 := 0x9b012492600881080010200a4a110e380)
    (m3 := 0x9b012492600881080010200a4a000e280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_16 ok_Table2_c45_35

private def t_Table2_c45_37 : NatCert :=
  .branch 122 t_Table2_c45_15 t_Table2_c45_36

private theorem ok_Table2_c45_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b452492656991490014310a4a110e380 10 t_Table2_c45_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a002082656991490014310a4a110e380)
    (m2 := 0x8a002082606980490014310a4a110e380)
    (m3 := 0x8a002082606980490004300a0a110e380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_15 ok_Table2_c45_36

private def t_Table2_c45_38 : NatCert :=
  .branch 32 t_Table2_c45_14 t_Table2_c45_37

private theorem ok_Table2_c45_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b452492656991490014310a5a110e380 10 t_Table2_c45_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b452492656991490014200a02100a380)
    (m2 := 0x9b452492656891080010200a02100a380)
    (m3 := 0x9b452082242891080010200a02100a380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_14 ok_Table2_c45_37

private def t_Table2_c45_39 : NatCert :=
  .branch 95 t_Table2_c45_13 t_Table2_c45_38

private theorem ok_Table2_c45_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4524926d6991490014310a5a110e380 10 t_Table2_c45_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b450410414911490014310a5a110e380)
    (m2 := 0x19450410414911490014110a5a110e380)
    (m3 := 0x19450410414911490014110858110c300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_13 ok_Table2_c45_38

private def t_Table2_c45_40 : NatCert :=
  .branch 25 t_Table2_c45_10 t_Table2_c45_39

private theorem ok_Table2_c45_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4524926d6991490014310a5a310e380 10 t_Table2_c45_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4524926d69914900143108500104100)
    (m2 := 0x9b4524926d69914100143108500104100)
    (m3 := 0x9b4504124569114100143108500104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_10 ok_Table2_c45_39

private def t_Table2_c45_41 : NatCert :=
  .branch 26 t_Table2_c45_7 t_Table2_c45_40

private theorem ok_Table2_c45_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4524926d6991490014310a5a710e380 10 t_Table2_c45_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4524926d6991490014300a4a000a280)
    (m2 := 0x9b4524926d6991480000200a4a000a280)
    (m3 := 0x9b4524822c6891480000200a4a000a280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_7 ok_Table2_c45_40

private def t_Table2_c45_42 : NatCert :=
  .branch 114 t_Table2_c45_6 t_Table2_c45_41

private theorem ok_Table2_c45_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4564926d6991490014310a5a710e380 10 t_Table2_c45_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a4000822d6991490014310a5a710e380)
    (m2 := 0x9a4000822c6891080014310a5a710e380)
    (m3 := 0x9a4000822c6891080000200a4a310e380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_6 ok_Table2_c45_41

private def t_Table2_c45_43 : NatCert :=
  .branch 50 t_Table2_c45_5 t_Table2_c45_42

private theorem ok_Table2_c45_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b4564926d6991490014710a5a710e380 10 t_Table2_c45_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b4564926d6991480000000a0a710e380)
    (m2 := 0x9b4564926c2981480000000a0a700a280)
    (m3 := 0x8b0460926c2981480000000a0a700a280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_5 ok_Table2_c45_42

private def t_Table2_c45_44 : NatCert :=
  .branch 120 t_Table2_c45_2 t_Table2_c45_43

private theorem ok_Table2_c45_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5564926d6991490014710a5a710e380 10 t_Table2_c45_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9a0020826d6991490014710a5a710e380)
    (m2 := 0x9a0020822c2881080014710a5a710e380)
    (m3 := 0x9a0020822c2881080010210a4a710e380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_2 ok_Table2_c45_43

private def t_Table2_c45_45 : NatCert :=
  .branch 86 t_Table2_c45_1 t_Table2_c45_44

private theorem ok_Table2_c45_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5564926d6d91490014710a5a710e380 10 t_Table2_c45_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b5564822c2080080014710a5a710e380)
    (m2 := 0x8b1424822c2080080004300a1a710e380)
    (m3 := 0x8b1424822c2080080004300a1a300a280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_1 ok_Table2_c45_44

private def t_Table2_c45_46 : NatCert :=
  .branch 38 t_Table2_c45_0 t_Table2_c45_45

private theorem ok_Table2_c45_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5564926d6d91490014710e5a710e380 10 t_Table2_c45_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b5564926d6d9149000020000a300e380)
    (m2 := 0x9b5564926d2c8108000020000a300e280)
    (m3 := 0x9b4460822d2c8108000020000a300e280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c45_0 ok_Table2_c45_45

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_45`. -/
theorem Table2_132_chunk_45 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b5564926d6d91490014710e5a710e380 10 c = true :=
  ⟨t_Table2_c45_46, ok_Table2_c45_46⟩

end ForbiddenDifferences
