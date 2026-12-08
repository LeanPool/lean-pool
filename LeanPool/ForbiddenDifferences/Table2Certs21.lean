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
# Branch-and-Bound Certificates for Table2 (Part 21)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c46_0 : NatCert :=
  (.leaf [
    0x0b51635d040d03020565718304817f8003224c5e400456382c1a04,
    0x5747021d174b450439117b2d04])

private theorem ok_Table2_c46_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8802002860c218a10300300424822828 9 t_Table2_c46_0 = true := by
  decide

private def t_Table2_c46_1 : NatCert :=
  (.leaf [
    0x7f8180037b5d3957044c225e180417110d0b041d476583044b052d0304,
    0x7a40025163457904325a145004])

private theorem ok_Table2_c46_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8e000028648318a10204200421922828 9 t_Table2_c46_1 = true := by
  decide

private def t_Table2_c46_2 : NatCert :=
  (.leaf [0x36300239017f79025e6e027c7602477102630302203e02])

private theorem ok_Table2_c46_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x92424008400000804241000100000008 8 t_Table2_c46_2 = true := by
  decide

private def t_Table2_c46_3 : NatCert :=
  (.leaf [0x5d010b1d3911047b4771650483797f037c3618035e6e02307602203e02])

private theorem ok_Table2_c46_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a424020600000804241000121020800 8 t_Table2_c46_3 = true := by
  decide

private def t_Table2_c46_4 : NatCert :=
  (.leaf [0x4b397f2d041d0b110d040571658304367c18035e6e02307602203e02, 0x63478145047b51795d04])

private theorem ok_Table2_c46_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a424028600208a04241200121022820 9 t_Table2_c46_4 = true := by
  decide

private def t_Table2_c46_5 : NatCert :=
  .branch 3 t_Table2_c46_3 t_Table2_c46_4

private theorem ok_Table2_c46_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a424028600208a04241200121022828 9 t_Table2_c46_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a424028600208a04241200121020800)
    (m2 := 0xa9a424028600208a04241000121020800)
    (m3 := 0xa9a424028600000804241000121020800) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_3 ok_Table2_c46_4

private def t_Table2_c46_6 : NatCert :=
  .branch 23 t_Table2_c46_2 t_Table2_c46_5

private theorem ok_Table2_c46_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a424028600208a04241200121822828 9 t_Table2_c46_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a424028600208a04241200100000008)
    (m2 := 0xa9a424028600200804241000100000008)
    (m3 := 0xa9a424008400000804241000100000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_2 ok_Table2_c46_5

private def t_Table2_c46_7 : NatCert :=
  (.leaf [
    0x7f813957045e367c1804110d170b0447716583044b052d03044c307603,
    0x1d6345037b5d517904740e086e04])

private theorem ok_Table2_c46_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a524028608218a00241200021826928 9 t_Table2_c46_7 = true := by
  decide

private def t_Table2_c46_8 : NatCert :=
  (.leaf [0x2c300254367c180474760271017b7f7903084402050302])

private theorem ok_Table2_c46_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9a520000001000100041100001000128 8 t_Table2_c46_8 = true := by
  decide

private def t_Table2_c46_9 : NatCert :=
  (.leaf [0x7f4b02572d517b0439458163042c083003367c1803058302747602544402])

private theorem ok_Table2_c46_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa98500008009208300241300001000120 8 t_Table2_c46_9 = true := by
  decide

private def t_Table2_c46_10 : NatCert :=
  (.leaf [0x05477165047f837903514b2d0304082c30035436187c04454402767402, 0x7b110b17048163573904])

private theorem ok_Table2_c46_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a520028009208b00241300001820928 9 t_Table2_c46_10 = true := by
  decide

private def t_Table2_c46_11 : NatCert :=
  .branch 13 t_Table2_c46_9 t_Table2_c46_10

private theorem ok_Table2_c46_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a520028009208b00241300001822928 9 t_Table2_c46_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a520028009208b00241300001000120)
    (m2 := 0xa9a520028009208b00241300001000120)
    (m3 := 0xa9a520008009208300241300001000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_9 ok_Table2_c46_10

private def t_Table2_c46_12 : NatCert :=
  .branch 29 t_Table2_c46_8 t_Table2_c46_11

private theorem ok_Table2_c46_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a520028009208b00241300021822928 9 t_Table2_c46_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9a520028009208b00241100001000128)
    (m2 := 0xa9a520028009000100041100001000128)
    (m3 := 0xa9a520000001000100041100001000128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_8 ok_Table2_c46_11

private def t_Table2_c46_13 : NatCert :=
  (.leaf [0x1a3002205a440381830271650d035436187c0411053903])

private theorem ok_Table2_c46_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa10020020041000100241000105022020 8 t_Table2_c46_13 = true := by
  decide

private def t_Table2_c46_14 : NatCert :=
  (.leaf [0x5e404c038101650583037a7c760371110d03393802180802])

private theorem ok_Table2_c46_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa14420020400010010300000001022120 8 t_Table2_c46_14 = true := by
  decide

private def t_Table2_c46_15 : NatCert :=
  (.leaf [0x5e545a1804084a6e440440684c22041a381462047a7c76030e0d020501, 0x2c36323004])

private theorem ok_Table2_c46_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14404104441014110145100405106120 8 t_Table2_c46_15 = true := by
  decide

private def t_Table2_c46_16 : NatCert :=
  (.leaf [
    0x404c1822041a381462047a807c76040e0d021139027105658304,
    0x2c363208045e545a3004444a6e6804])

private theorem ok_Table2_c46_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x914424124441014110345100405126120 9 t_Table2_c46_16 = true := by
  decide

private def t_Table2_c46_17 : NatCert :=
  .branch 129 t_Table2_c46_15 t_Table2_c46_16

private theorem ok_Table2_c46_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14424124441014110345100405126120 9 t_Table2_c46_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x14404124441014110345100405126120)
    (m2 := 0x14404104441014110345100405126120)
    (m3 := 0x14404104441014110145100405126120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_15 ok_Table2_c46_16

private def t_Table2_c46_18 : NatCert :=
  .branch 32 t_Table2_c46_14 t_Table2_c46_17

private theorem ok_Table2_c46_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14424124441014110345100505126120 9 t_Table2_c46_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb14424124441014110340000001022120)
    (m2 := 0xb14424124440010010300000001022120)
    (m3 := 0xb14420020400010010300000001022120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_14 ok_Table2_c46_17

private def t_Table2_c46_19 : NatCert :=
  .branch 116 t_Table2_c46_13 t_Table2_c46_18

private theorem ok_Table2_c46_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb14524124441014110345100505126120 9 t_Table2_c46_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa10020020441014110345100505126120)
    (m2 := 0xa10020020041000100345100505126120)
    (m3 := 0xa10020020041000100241000105126120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_13 ok_Table2_c46_18

private def t_Table2_c46_20 : NatCert :=
  (.leaf [0x205a020e1a1438043244086e042c2d02050b020d7902547c02])

private theorem ok_Table2_c46_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12004000041000100104300104106920 8 t_Table2_c46_20 = true := by
  decide

private def t_Table2_c46_21 : NatCert :=
  (.leaf [0x205a54031a3814032c2d02395d02577f6345044432086e040583027b7c02])

private theorem ok_Table2_c46_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x898004008249000300304300104100120 8 t_Table2_c46_21 = true := by
  decide

private def t_Table2_c46_22 : NatCert :=
  (.leaf [
    0x0e2c381a0445637f790420145a034432086e04052d0303547c02,
    0x1d113957047b0b5d17048365477104])

private theorem ok_Table2_c46_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a024028249000b00304300124924928 9 t_Table2_c46_22 = true := by
  decide

private def t_Table2_c46_23 : NatCert :=
  .branch 13 t_Table2_c46_21 t_Table2_c46_22

private theorem ok_Table2_c46_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a024028249000b00304300124926928 9 t_Table2_c46_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x89a024028249000b00304300104100120)
    (m2 := 0x89a024028249000b00304300104100120)
    (m3 := 0x89a024008249000300304300104100120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_21 ok_Table2_c46_22

private def t_Table2_c46_24 : NatCert :=
  .branch 129 t_Table2_c46_20 t_Table2_c46_23

private theorem ok_Table2_c46_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9a024028249000b00304300124926928 9 t_Table2_c46_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x12004028249000b00304300124926928)
    (m2 := 0x12004000041000b00304300124926928)
    (m3 := 0x12004000041000100104300124926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_20 ok_Table2_c46_23

private def t_Table2_c46_25 : NatCert :=
  (.leaf [0x5e180240440262140205014b79020d0b027c7602])

private theorem ok_Table2_c46_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12400004400008110000000001102820 8 t_Table2_c46_25 = true := by
  decide

private def t_Table2_c46_26 : NatCert :=
  (.leaf [0x201a5436040e38321404402218036e68625e04052d024b79020d0b02, 0x4a44500804])

private theorem ok_Table2_c46_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x200410440110c110144200505106920 8 t_Table2_c46_26 = true := by
  decide

private def t_Table2_c46_27 : NatCert :=
  (.leaf [0x4a2068220436545a30041a14386204405e187c047a79024b052d030d0b02, 0x0e74500332086e4404])

private theorem ok_Table2_c46_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1610410444110c110145200505106920 9 t_Table2_c46_27 = true := by
  decide

private def t_Table2_c46_28 : NatCert :=
  .branch 118 t_Table2_c46_26 t_Table2_c46_27

private theorem ok_Table2_c46_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1650410444110c110145200505106920 9 t_Table2_c46_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x200410444110c110145200505106920)
    (m2 := 0x200410440110c110145200505106920)
    (m3 := 0x200410440110c110144200505106920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_26 ok_Table2_c46_27

private def t_Table2_c46_29 : NatCert :=
  .branch 44 t_Table2_c46_25 t_Table2_c46_28

private theorem ok_Table2_c46_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1650410444110c110145300505106920 9 t_Table2_c46_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1650410444110c110000000001106920)
    (m2 := 0x16504104400008110000000001102820)
    (m3 := 0x12400004400008110000000001102820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_25 ok_Table2_c46_28

private def t_Table2_c46_30 : NatCert :=
  (.leaf [0x572d1d110444206203545a36300417180263470b5d0405716583040d0302, 0x4b39457f04084a02])

private theorem ok_Table2_c46_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x88002002c24900cb00241200121822928 9 t_Table2_c46_30 = true := by
  decide

private def t_Table2_c46_31 : NatCert :=
  (.leaf [0x0d47710b047b11395704457f796304054b03035d5e024044027c7602, 0x1d83176504])

private theorem ok_Table2_c46_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a420028608008b10200000020822828 8 t_Table2_c46_31 = true := by
  decide

private def t_Table2_c46_32 : NatCert :=
  (.leaf [0x0d11710b047b395d57047f7983036345030340185e036244027c807603, 0x4b054703171d6503])

private theorem ok_Table2_c46_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42002c608008b10200000021822828 9 t_Table2_c46_32 = true := by
  decide

private def t_Table2_c46_33 : NatCert :=
  .branch 20 t_Table2_c46_31 t_Table2_c46_32

private theorem ok_Table2_c46_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42002c608008b10200000021922828 9 t_Table2_c46_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42002c608008b10200000020822828)
    (m2 := 0x99a42002c608008b10200000020822828)
    (m3 := 0x99a420028608008b10200000020822828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_31 ok_Table2_c46_32

private def t_Table2_c46_34 : NatCert :=
  (.leaf [0x39630b5d04477b6571047f7983030d03021a30025a2044035436187c04, 0x4b1d1745041105572d04])

private theorem ok_Table2_c46_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a020028249008b00241200125822828 9 t_Table2_c46_34 = true := by
  decide

private def t_Table2_c46_35 : NatCert :=
  (.leaf [0x4b5d02572d7b03446e02397f456304404a6822045e5436030583027c7602])

private theorem ok_Table2_c46_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89840410860900c310240200400000020 8 t_Table2_c46_35 = true := by
  decide

private def t_Table2_c46_36 : NatCert :=
  (.leaf [
    0x45637f790447658371044b052d0304446e02404a6822045e5436037c7602,
    0x1d113957047b170b5d04])

private theorem ok_Table2_c46_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a42412860900cb10240200420820828 9 t_Table2_c46_36 = true := by
  decide

private def t_Table2_c46_37 : NatCert :=
  .branch 13 t_Table2_c46_35 t_Table2_c46_36

private theorem ok_Table2_c46_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a42412860900cb10240200420822828 9 t_Table2_c46_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x89a42412860900cb10240200400000020)
    (m2 := 0x89a42412860900cb10240200400000020)
    (m3 := 0x89a42410860900c310240200400000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_35 ok_Table2_c46_36

private def t_Table2_c46_38 : NatCert :=
  (.leaf [0x1d11026571020d0e02367c02837f023076022d0302182202])

private theorem ok_Table2_c46_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x890420020000000000041200421026008 8 t_Table2_c46_38 = true := by
  decide

private def t_Table2_c46_39 : NatCert :=
  (.leaf [0x0d7165031d112d03184002837f024503025008027c76023801])

private theorem ok_Table2_c46_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x890420020000100210100200021022108 8 t_Table2_c46_39 = true := by
  decide

private def t_Table2_c46_40 : NatCert :=
  (.leaf [0x1d0d11037f2d026e62680371658303504a2203450302807602])

private theorem ok_Table2_c46_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x980424124000104200000200420022008 8 t_Table2_c46_40 = true := by
  decide

private def t_Table2_c46_41 : NatCert :=
  (.leaf [0x1d8365035001407c1803086e68030d7111035a3076037f45022d0302])

private theorem ok_Table2_c46_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x890424120040100210001200021022108 8 t_Table2_c46_41 = true := by
  decide

private def t_Table2_c46_42 : NatCert :=
  (.leaf [0x50404a22046e6862030d1d1103457f02807c7603657183032d0302, 0x0e181a540408325a3004])

private theorem ok_Table2_c46_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x990424124041104210005200425026108 9 t_Table2_c46_42 = true := by
  decide

private def t_Table2_c46_43 : NatCert :=
  .branch 56 t_Table2_c46_41 t_Table2_c46_42

private theorem ok_Table2_c46_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x990424124041104210105200425026108 9 t_Table2_c46_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x990424124041100210001200425026108)
    (m2 := 0x990424120040100210001200021022108)
    (m3 := 0x890424120040100210001200021022108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_41 ok_Table2_c46_42

private def t_Table2_c46_44 : NatCert :=
  .branch 54 t_Table2_c46_40 t_Table2_c46_43

private theorem ok_Table2_c46_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x990424124041104210145200425026108 9 t_Table2_c46_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x990424124041104200000200425026108)
    (m2 := 0x990424124000104200000200420022008)
    (m3 := 0x980424124000104200000200420022008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_40 ok_Table2_c46_43

private def t_Table2_c46_45 : NatCert :=
  .branch 32 t_Table2_c46_39 t_Table2_c46_44

private theorem ok_Table2_c46_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x990424124041104210145200525026108 9 t_Table2_c46_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x990424124041104210140200021022108)
    (m2 := 0x990424124040100210100200021022108)
    (m3 := 0x990420020000100210100200021022108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_39 ok_Table2_c46_44

private def t_Table2_c46_46 : NatCert :=
  .branch 68 t_Table2_c46_38 t_Table2_c46_45

private theorem ok_Table2_c46_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x990424124041104310145200525026108 9 t_Table2_c46_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x990424124040000000041200525026108)
    (m2 := 0x990420020000000000041200421026108)
    (m3 := 0x890420020000000000041200421026008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_38 ok_Table2_c46_45

private def t_Table2_c46_47 : NatCert :=
  (.leaf [0x5a3032080420686e62047b2d020e0d025e184022046571058304807c7603, 0x4a5002361a385404])

private theorem ok_Table2_c46_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x918424124441104010145200505006120 9 t_Table2_c46_47 = true := by
  decide

private def t_Table2_c46_48 : NatCert :=
  (.leaf [0x117b0b1704391d635704470d6571047f837903054b2d03047c7602, 0x380108500218405e03])

private theorem ok_Table2_c46_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a420028408108810300200021822928 9 t_Table2_c46_48 = true := by
  decide

private def t_Table2_c46_49 : NatCert :=
  (.leaf [0x360e021d63395704185e22030d65477104837f7903054b2d03047c7602, 0x3001117b0b1704])

private theorem ok_Table2_c46_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x89a420028408008800241200421826828 9 t_Table2_c46_49 = true := by
  decide

private def t_Table2_c46_50 : NatCert :=
  (.leaf [0x5e545a3004360e3238044a402268047c8076036263027f797b030d1d02, 0x506e0208181a03])

private theorem ok_Table2_c46_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a40410c441104010145000425006100 9 t_Table2_c46_50 = true := by
  decide

private def t_Table2_c46_51 : NatCert :=
  (.leaf [0x6e4a405004545e5a3004323822031a6862037c8076037f79027b71020301, 0x36080e1804])

private theorem ok_Table2_c46_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19a424104441104010145000405004108 9 t_Table2_c46_51 = true := by
  decide

private def t_Table2_c46_52 : NatCert :=
  (.leaf [0x1163390b04470d7165047f7983036e6268034b2d03034a502203807602, 0x17017b5702])

private theorem ok_Table2_c46_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x98a42412c00810c800200200400822808 9 t_Table2_c46_52 = true := by
  decide

private def t_Table2_c46_53 : NatCert :=
  (.leaf [0x470d65710463113957047f837903621a025e18022d0302807c7603303202, 0x7b0b1703])

private theorem ok_Table2_c46_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42002c408000800205200005822808 9 t_Table2_c46_53 = true := by
  decide

private def t_Table2_c46_54 : NatCert :=
  (.leaf [0x394b2d57040d477165047f8379037c18026303027630021a8038035e6802, 0x7b11170b04])

private theorem ok_Table2_c46_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a420128408008800301200005822808 9 t_Table2_c46_54 = true := by
  decide

private def t_Table2_c46_55 : NatCert :=
  (.leaf [
    0x3008325a040d477165045e401822047f837903807c76034b2d0303,
    0x7b170b0311633957041a380e5404686e6203])

private theorem ok_Table2_c46_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c449008810305200405826908 10 t_Table2_c46_55 = true := by
  decide

private def t_Table2_c46_56 : NatCert :=
  .branch 80 t_Table2_c46_54 t_Table2_c46_55

private theorem ok_Table2_c46_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c449108810305200405826908 10 t_Table2_c46_56 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a424128408008800305200405826908)
    (m2 := 0x99a420128408008800301200005826908)
    (m3 := 0x99a420128408008800301200005822808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_54 ok_Table2_c46_55

private def t_Table2_c46_57 : NatCert :=
  .branch 74 t_Table2_c46_53 t_Table2_c46_56

private theorem ok_Table2_c46_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c810305200405826908 10 t_Table2_c46_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c408000800205200405826908)
    (m2 := 0x99a42002c408000800205200005826908)
    (m3 := 0x99a42002c408000800205200005822808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_53 ok_Table2_c46_56

private def t_Table2_c46_58 : NatCert :=
  .branch 54 t_Table2_c46_52 t_Table2_c46_57

private theorem ok_Table2_c46_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c810345200405826908 10 t_Table2_c46_58 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c44910c800200200405826908)
    (m2 := 0x99a42412c00810c800200200400822808)
    (m3 := 0x98a42412c00810c800200200400822808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_52 ok_Table2_c46_57

private def t_Table2_c46_59 : NatCert :=
  .branch 29 t_Table2_c46_51 t_Table2_c46_58

private theorem ok_Table2_c46_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c810345200425826908 10 t_Table2_c46_59 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c44910c810345000405004108)
    (m2 := 0x99a42412c449104010145000405004108)
    (m3 := 0x99a424104441104010145000405004108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_51 ok_Table2_c46_58

private def t_Table2_c46_60 : NatCert :=
  .branch 5 t_Table2_c46_50 t_Table2_c46_59

private theorem ok_Table2_c46_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c810345200425826928 10 t_Table2_c46_60 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c44910c810345200425006100)
    (m2 := 0x99a42412c44910c810145000425006100)
    (m3 := 0x99a42412c441104010145000425006100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_50 ok_Table2_c46_59

private def t_Table2_c46_61 : NatCert :=
  .branch 68 t_Table2_c46_49 t_Table2_c46_60

private theorem ok_Table2_c46_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c910345200425826928 10 t_Table2_c46_61 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c448008800241200425826928)
    (m2 := 0x99a420028408008800241200421826928)
    (m3 := 0x89a420028408008800241200421826828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_49 ok_Table2_c46_60

private def t_Table2_c46_62 : NatCert :=
  .branch 32 t_Table2_c46_48 t_Table2_c46_61

private theorem ok_Table2_c46_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910c910345200525826928 10 t_Table2_c46_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c44910c910340200021822928)
    (m2 := 0x99a42412c448108810300200021822928)
    (m3 := 0x99a420028408108810300200021822928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_48 ok_Table2_c46_61

private def t_Table2_c46_63 : NatCert :=
  .branch 69 t_Table2_c46_47 t_Table2_c46_62

private theorem ok_Table2_c46_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c44910cb10345200525826928 10 t_Table2_c46_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c441104010145200525826928)
    (m2 := 0x998424124441104010145200505006928)
    (m3 := 0x918424124441104010145200505006120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_47 ok_Table2_c46_62

private def t_Table2_c46_64 : NatCert :=
  .branch 93 t_Table2_c46_46 t_Table2_c46_63

private theorem ok_Table2_c46_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c64910cb10345200525826928 10 t_Table2_c46_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a424124041104b10345200525826928)
    (m2 := 0x990424124041104310145200525826928)
    (m3 := 0x990424124041104310145200525026108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_46 ok_Table2_c46_63

private def t_Table2_c46_65 : NatCert :=
  .branch 20 t_Table2_c46_37 t_Table2_c46_64

private theorem ok_Table2_c46_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a42412c64910cb10345200525926928 10 t_Table2_c46_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a42412c64910cb10345200420822828)
    (m2 := 0x99a42412c64910cb10240200420822828)
    (m3 := 0x99a42412860900cb10240200420822828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_37 ok_Table2_c46_64

private def t_Table2_c46_66 : NatCert :=
  .branch 116 t_Table2_c46_34 t_Table2_c46_65

private theorem ok_Table2_c46_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a52412c64910cb10345200525926928 10 t_Table2_c46_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x89a02002864910cb10345200525926928)
    (m2 := 0x89a020028249008b00345200525926928)
    (m3 := 0x89a020028249008b00241200125926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_34 ok_Table2_c46_65

private def t_Table2_c46_67 : NatCert :=
  .branch 44 t_Table2_c46_33 t_Table2_c46_66

private theorem ok_Table2_c46_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99a52412c64910cb10345300525926928 10 t_Table2_c46_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x99a52412c64910cb10200000021926928)
    (m2 := 0x99a52412c608008b10200000021922828)
    (m3 := 0x99a42002c608008b10200000021922828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_33 ok_Table2_c46_66

private def t_Table2_c46_68 : NatCert :=
  .branch 122 t_Table2_c46_30 t_Table2_c46_67

private theorem ok_Table2_c46_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x99e52412c64910cb10345300525926928 10 t_Table2_c46_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x88002002c64910cb10345300525926928)
    (m2 := 0x88002002c24900cb10345300525926928)
    (m3 := 0x88002002c24900cb00241200125926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_30 ok_Table2_c46_67

private def t_Table2_c46_69 : NatCert :=
  .branch 129 t_Table2_c46_29 t_Table2_c46_68

private theorem ok_Table2_c46_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c64910cb10345300525926928 10 t_Table2_c46_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1650412c64910cb10345300525926928)
    (m2 := 0x1650410444110cb10345300525926928)
    (m3 := 0x1650410444110c110145300525926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_29 ok_Table2_c46_68

private def t_Table2_c46_70 : NatCert :=
  .branch 76 t_Table2_c46_24 t_Table2_c46_69

private theorem ok_Table2_c46_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c64911cb10345300525926928 10 t_Table2_c46_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9e52412c249000b00345300525926928)
    (m2 := 0xa9a024028249000b00304300124926928)
    (m3 := 0xa9a024028249000b00304300124926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_24 ok_Table2_c46_69

private def t_Table2_c46_71 : NatCert :=
  .branch 81 t_Table2_c46_19 t_Table2_c46_70

private theorem ok_Table2_c46_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c64931cb10345300525926928 10 t_Table2_c46_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9e524124441014110345300525926928)
    (m2 := 0xb14524124441014110345100505926928)
    (m3 := 0xb14524124441014110345100505126120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_19 ok_Table2_c46_70

private def t_Table2_c46_72 : NatCert :=
  .branch 92 t_Table2_c46_12 t_Table2_c46_71

private theorem ok_Table2_c46_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c74931cb10345300525926928 10 t_Table2_c46_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9e520028009208b10345300525926928)
    (m2 := 0xa9a520028009208b00241300525926928)
    (m3 := 0xa9a520028009208b00241300021822928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_12 ok_Table2_c46_71

private def t_Table2_c46_73 : NatCert :=
  .branch 62 t_Table2_c46_7 t_Table2_c46_72

private theorem ok_Table2_c46_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c74931cb14345300525926928 10 t_Table2_c46_73 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9e52412c749218a00241200525926928)
    (m2 := 0xb9e524028608218a00241200021826928)
    (m3 := 0xa9a524028608218a00241200021826928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_7 ok_Table2_c46_72

private def t_Table2_c46_74 : NatCert :=
  .branch 86 t_Table2_c46_6 t_Table2_c46_73

private theorem ok_Table2_c46_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e52412c74d31cb14345300525926928 10 t_Table2_c46_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9e524028600208a14345300525926928)
    (m2 := 0xa9a424028600208a04241200125926928)
    (m3 := 0xa9a424028600208a04241200121822828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_6 ok_Table2_c46_73

private def t_Table2_c46_75 : NatCert :=
  .branch 114 t_Table2_c46_1 t_Table2_c46_74

private theorem ok_Table2_c46_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9e56412c74d31cb14345300525926928 10 t_Table2_c46_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8e00002874d31cb14345300525926928)
    (m2 := 0xb8e000028648318a10345300525926928)
    (m3 := 0xb8e000028648318a10204200421926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_1 ok_Table2_c46_74

private def t_Table2_c46_76 : NatCert :=
  .branch 120 t_Table2_c46_0 t_Table2_c46_75

private theorem ok_Table2_c46_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9f56412c74d31cb14345300525926928 10 t_Table2_c46_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb8802002c74d31cb14345300525926928)
    (m2 := 0xb8802002860c218a14345300525926928)
    (m3 := 0xb8802002860c218a10300300425926928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c46_0 ok_Table2_c46_75

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_46`. -/
theorem Table2_132_chunk_46 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9f56412c74d31cb14345300525926928 10 c = true :=
  ⟨t_Table2_c46_76, ok_Table2_c46_76⟩

private def t_Table2_c47_0 : NatCert :=
  (.leaf [0x1f316d83045f6b7d7b0453290b630481800256381a2c04225e4003, 0x5901650d027119430704])

private theorem ok_Table2_c47_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb28022828c24800090102120486002880 9 t_Table2_c47_0 = true := by
  decide

private def t_Table2_c47_1 : NatCert :=
  (.leaf [0x6b31430704597d81830453290b63046d6e025e407c0374503222045a7602, 0x0d1f02715f657b04])

private theorem ok_Table2_c47_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa38526828c60900090006020480002880 9 t_Table2_c47_1 = true := by
  decide

private def t_Table2_c47_2 : NatCert :=
  (.leaf [0x316d4307045f7d6b7b04405e18035965818304290b5363047a7c7603, 0x71190d0308500256743803])

private theorem ok_Table2_c47_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa3c522828c24900090102020003002980 9 t_Table2_c47_2 = true := by
  decide

private def t_Table2_c47_3 : NatCert :=
  (.leaf [0x6529817b040d070b03711f836d041854026362025e6840037c727603, 0x535f19037d6b594304])

private theorem ok_Table2_c47_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa3846292cc21800090000020083002880 9 t_Table2_c47_3 = true := by
  decide

private def t_Table2_c47_4 : NatCert :=
  (.leaf [
    0x74684022047a7c800371817d7b046b6d43070431651f830453290b6304,
    0x0d5f1903386272036e0e02])

private theorem ok_Table2_c47_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c16692c800800090102020482006880 9 t_Table2_c47_4 = true := by
  decide

private def t_Table2_c47_5 : NatCert :=
  (.leaf [0x6b657b81040d31076d0453290b63047c18023630025444023e5c02, 0x5f597d430471191f8304])

private theorem ok_Table2_c47_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa38022828921800184043020083002880 9 t_Table2_c47_5 = true := by
  decide

private def t_Table2_c47_6 : NatCert :=
  (.leaf [0x5c68402204716b0b7b045f1943070459311f830465298163047a807603, 0x6d7d0d03626e02081402])

private theorem ok_Table2_c47_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb2c42692c920000090002020482102980 9 t_Table2_c47_6 = true := by
  decide

private def t_Table2_c47_7 : NatCert :=
  (.leaf [0x4331076d04597d8381045329630b047230022644620308361803, 0x5f6b1903710d651f04])

private theorem ok_Table2_c47_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa2006282c820800180043024083002980 9 t_Table2_c47_7 = true := by
  decide

private def t_Table2_c47_8 : NatCert :=
  (.leaf [0x5f6b657b047d5981830453290b63047c5e361804266e023076023e01, 0x710d191f046d31430704])

private theorem ok_Table2_c47_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa38426828c20800084043024083002880 9 t_Table2_c47_8 = true := by
  decide

private def t_Table2_c47_9 : NatCert :=
  (.leaf [0x5c38140e04260836300440221803727c76038081021f6d02290b02, 0x6e2c50033e44686204])

private theorem ok_Table2_c47_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x310446104100100114141124481104900 9 t_Table2_c47_9 = true := by
  decide

private def t_Table2_c47_10 : NatCert :=
  (.leaf [0x6e26502c0462383e44044068225e0408360e1804807c7603303102596302, 0x5c1402])

private theorem ok_Table2_c47_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11040410c520100114143104401104100 9 t_Table2_c47_10 = true := by
  decide

private def t_Table2_c47_11 : NatCert :=
  (.leaf [0x1f19830331436d07046b7d817b0453290b630418405e0322502603148002, 0x5901650d02])

private theorem ok_Table2_c47_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb28002828420900090002024483102880 9 t_Table2_c47_11 = true := by
  decide

private def t_Table2_c47_12 : NatCert :=
  (.leaf [0x6b7d817b04316d43070453590b63047c3618033076028038025e6802, 0x29650d03191f8303])

private theorem ok_Table2_c47_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb38402928420800080143020083002880 9 t_Table2_c47_12 = true := by
  decide

private def t_Table2_c47_13 : NatCert :=
  (.leaf [0x191f83036b3143070453590b63041401187c360338223e03307602, 0x29650d037d817b03])

private theorem ok_Table2_c47_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa38400828020800084143020483102880 9 t_Table2_c47_13 = true := by
  decide

private def t_Table2_c47_14 : NatCert :=
  (.leaf [0x311f6d83046b65817b0453290b630419180230362c03082644037c7602, 0x597d43030d0702])

private theorem ok_Table2_c47_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa38402828020800180043124083002980 9 t_Table2_c47_14 = true := by
  decide

private def t_Table2_c47_15 : NatCert :=
  (.leaf [
    0x6840225e042965817b04311f6d830453590b63040814180e04807c7603,
    0x7d0d026b4319070436262c300438443e6204])

private theorem ok_Table2_c47_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3840292c420800194143124483106980 10 t_Table2_c47_15 = true := by
  decide

private def t_Table2_c47_16 : NatCert :=
  .branch 92 t_Table2_c47_14 t_Table2_c47_15

private theorem ok_Table2_c47_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3840292c520800194143124483106980 10 t_Table2_c47_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb38402828020800194143124483106980)
    (m2 := 0xa38402828020800180043124483106980)
    (m3 := 0xa38402828020800180043124083002980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_14 ok_Table2_c47_15

private def t_Table2_c47_17 : NatCert :=
  .branch 110 t_Table2_c47_13 t_Table2_c47_16

private theorem ok_Table2_c47_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3840692c520800194143124483106980 10 t_Table2_c47_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa38400828020800194143124483106980)
    (m2 := 0xa38400828020800084143124483106980)
    (m3 := 0xa38400828020800084143020483106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_13 ok_Table2_c47_16

private def t_Table2_c47_18 : NatCert :=
  .branch 80 t_Table2_c47_12 t_Table2_c47_17

private theorem ok_Table2_c47_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3840692c520900194143124483106980 10 t_Table2_c47_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb38406928420800080143124483106980)
    (m2 := 0xb38402928420800080143020083106980)
    (m3 := 0xb38402928420800080143020083002880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_12 ok_Table2_c47_17

private def t_Table2_c47_19 : NatCert :=
  .branch 114 t_Table2_c47_11 t_Table2_c47_18

private theorem ok_Table2_c47_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3844692c520900194143124483106980 10 t_Table2_c47_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb28002828520900194143124483106980)
    (m2 := 0xb28002828420900090143124483106980)
    (m3 := 0xb28002828420900090002024483106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_11 ok_Table2_c47_18

private def t_Table2_c47_20 : NatCert :=
  .branch 113 t_Table2_c47_10 t_Table2_c47_19

private theorem ok_Table2_c47_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3846692c520900194143124483106980 10 t_Table2_c47_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11040410c520900194143124483106980)
    (m2 := 0x11040410c520100114143124483106980)
    (m3 := 0x11040410c520100114143104401106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_10 ok_Table2_c47_19

private def t_Table2_c47_21 : NatCert :=
  .branch 95 t_Table2_c47_9 t_Table2_c47_20

private theorem ok_Table2_c47_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3846692cd20900194143124483106980 10 t_Table2_c47_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb38446104100100194143124483106980)
    (m2 := 0x310446104100100114141124483106980)
    (m3 := 0x310446104100100114141124481104900) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_9 ok_Table2_c47_20

private def t_Table2_c47_22 : NatCert :=
  .branch 86 t_Table2_c47_8 t_Table2_c47_21

private theorem ok_Table2_c47_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3846692cd24900194143124483106980 10 t_Table2_c47_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb38466828c20800094143124483106980)
    (m2 := 0xa38426828c20800084043024083106980)
    (m3 := 0xa38426828c20800084043024083002880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_8 ok_Table2_c47_21

private def t_Table2_c47_23 : NatCert :=
  .branch 122 t_Table2_c47_7 t_Table2_c47_22

private theorem ok_Table2_c47_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c46692cd24900194143124483106980 10 t_Table2_c47_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2006282cd24900194143124483106980)
    (m2 := 0xa2006282c820800194143124483106980)
    (m3 := 0xa2006282c820800180043024083106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_7 ok_Table2_c47_22

private def t_Table2_c47_24 : NatCert :=
  .branch 84 t_Table2_c47_6 t_Table2_c47_23

private theorem ok_Table2_c47_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c46692cd25900194143124483106980 10 t_Table2_c47_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb3c46692c920000094143124483106980)
    (m2 := 0xb2c42692c920000090002020483106980)
    (m3 := 0xb2c42692c920000090002020482102980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_6 ok_Table2_c47_23

private def t_Table2_c47_25 : NatCert :=
  .branch 116 t_Table2_c47_5 t_Table2_c47_24

private theorem ok_Table2_c47_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c56692cd25900194143124483106980 10 t_Table2_c47_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa38022828d25900194143124483106980)
    (m2 := 0xa38022828921800184143124483106980)
    (m3 := 0xa38022828921800184043020083106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_5 ok_Table2_c47_24

private def t_Table2_c47_26 : NatCert :=
  .branch 90 t_Table2_c47_4 t_Table2_c47_25

private theorem ok_Table2_c47_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c56692cd65900194143124483106980 10 t_Table2_c47_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb3c56692c800800194143124483106980)
    (m2 := 0xb3c16692c800800090102020483106980)
    (m3 := 0xb3c16692c800800090102020482006880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_4 ok_Table2_c47_25

private def t_Table2_c47_27 : NatCert :=
  .branch 50 t_Table2_c47_3 t_Table2_c47_26

private theorem ok_Table2_c47_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c56692cd65900194147124483106980 10 t_Table2_c47_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb3c56692cd65900090000020083106980)
    (m2 := 0xb3c56692cc21800090000020083002880)
    (m3 := 0xa3846292cc21800090000020083002880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_3 ok_Table2_c47_26

private def t_Table2_c47_28 : NatCert :=
  .branch 32 t_Table2_c47_2 t_Table2_c47_27

private theorem ok_Table2_c47_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c56692cd65900194147124583106980 10 t_Table2_c47_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb3c56692cd65900194142020003002980)
    (m2 := 0xb3c56692cd64900090102020003002980)
    (m3 := 0xb3c522828c24900090102020003002980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_2 ok_Table2_c47_27

private def t_Table2_c47_29 : NatCert :=
  .branch 26 t_Table2_c47_1 t_Table2_c47_28

private theorem ok_Table2_c47_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3c56692cd65900194147124587106980 10 t_Table2_c47_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb3c56692cd65900194147020480002880)
    (m2 := 0xb3c56692cd65900090006020480002880)
    (m3 := 0xb3c526828c60900090006020480002880) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_1 ok_Table2_c47_28

private def t_Table2_c47_30 : NatCert :=
  .branch 120 t_Table2_c47_0 t_Table2_c47_29

private theorem ok_Table2_c47_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3d56692cd65900194147124587106980 10 t_Table2_c47_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb2802282cd65900194147124587106980)
    (m2 := 0xb28022828c24800094147124587106980)
    (m3 := 0xb28022828c24800090102120487106980) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c47_0 ok_Table2_c47_29

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_47`. -/
theorem Table2_132_chunk_47 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb3d56692cd65900194147124587106980 10 c = true :=
  ⟨t_Table2_c47_30, ok_Table2_c47_30⟩

end ForbiddenDifferences
