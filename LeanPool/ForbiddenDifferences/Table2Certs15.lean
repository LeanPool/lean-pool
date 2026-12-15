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
# Branch-and-Bound Certificates for Table2 (Part 15)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c36_0 : NatCert :=
  (.leaf [0x213f494504404c025d5e026d4f3103222c0256388003])

private theorem ok_Table2_c36_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100002000604092218102100600000000 8 t_Table2_c36_0 = true := by
  decide

private def t_Table2_c36_1 : NatCert :=
  (.leaf [0x2c0156381a8004224c405e041f67020337025d291703])

private theorem ok_Table2_c36_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100000080604010010180120484800008 8 t_Table2_c36_1 = true := by
  decide

private def t_Table2_c36_2 : NatCert :=
  (.leaf [
    0x13310d07041f5b678304175d5329042b2c0256381a8004224c405e04,
    0x496d251b0403453f21047d43376104])

private theorem ok_Table2_c36_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200020826848122981821a268c882088 9 t_Table2_c36_2 = true := by
  decide

private def t_Table2_c36_3 : NatCert :=
  .branch 79 t_Table2_c36_1 t_Table2_c36_2

private theorem ok_Table2_c36_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200020826848922981821a268c882088 9 t_Table2_c36_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200020806040100101821a268c882088)
    (m2 := 0x100000080604010010180120484882088)
    (m3 := 0x100000080604010010180120484800008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_1 ok_Table2_c36_2

private def t_Table2_c36_4 : NatCert :=
  .branch 25 t_Table2_c36_0 t_Table2_c36_3

private theorem ok_Table2_c36_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200020826848922981821a268e882088 9 t_Table2_c36_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x920002082684892298182100600000008)
    (m2 := 0x920002082684892218102100600000000)
    (m3 := 0x920002000604092218102100600000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_0 ok_Table2_c36_3

private def t_Table2_c36_5 : NatCert :=
  (.leaf [
    0x191b37610426082c300413310307042b677d83040d175329045436187c04,
    0x6d25491f044344024f453f2104])

private theorem ok_Table2_c36_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300020820018823880c31a628b882188 9 t_Table2_c36_5 = true := by
  decide

private def t_Table2_c36_6 : NatCert :=
  (.leaf [0x4a4c0222210213370217532903505a3203405e7c03])

private theorem ok_Table2_c36_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000000440914010084020600880000 8 t_Table2_c36_6 = true := by
  decide

private def t_Table2_c36_7 : NatCert :=
  (.leaf [0x6e01224c0217290250325a031331025d61025e407c03])

private theorem ok_Table2_c36_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10004002640110010006020400880000 8 t_Table2_c36_7 = true := by
  decide

private def t_Table2_c36_8 : NatCert :=
  (.leaf [0x224c024a6e021f67025a32025d2917035e407c03033702])

private theorem ok_Table2_c36_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10004080640014010084020480800008 8 t_Table2_c36_8 = true := by
  decide

private def t_Table2_c36_9 : NatCert :=
  (.leaf [0x13310d07041729535d0403213f45042b671f8304224c02406e027d7c02, 0x2543613704])

private theorem ok_Table2_c36_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300040822008102980820a2680882088 8 t_Table2_c36_9 = true := by
  decide

private def t_Table2_c36_10 : NatCert :=
  (.leaf [
    0x1729535d045b213f45042b671f8304224a4c03506e3203405e7c03,
    0x13250243617d370403310d0704])

private theorem ok_Table2_c36_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300040826809142980860a2680882088 9 t_Table2_c36_10 = true := by
  decide

private def t_Table2_c36_11 : NatCert :=
  .branch 90 t_Table2_c36_9 t_Table2_c36_10

private theorem ok_Table2_c36_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300040826c09142980860a2680882088 9 t_Table2_c36_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8300040822008102980860a2680882088)
    (m2 := 0x8300040822008102980820a2680882088)
    (m3 := 0x8300040822008102980820a2680882088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_9 ok_Table2_c36_10

private def t_Table2_c36_12 : NatCert :=
  .branch 79 t_Table2_c36_8 t_Table2_c36_11

private theorem ok_Table2_c36_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300040826c09942980860a2680882088 9 t_Table2_c36_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8300040806400140100860a2680882088)
    (m2 := 0x10004080640014010084020480882088)
    (m3 := 0x10004080640014010084020480800008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_8 ok_Table2_c36_11

private def t_Table2_c36_13 : NatCert :=
  .branch 73 t_Table2_c36_7 t_Table2_c36_12

private theorem ok_Table2_c36_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300040826c09962980860a2680882088 9 t_Table2_c36_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8300040826401100100060a2680882088)
    (m2 := 0x810004002640110010006020400882088)
    (m3 := 0x10004002640110010006020400880000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_7 ok_Table2_c36_12

private def t_Table2_c36_14 : NatCert :=
  .branch 109 t_Table2_c36_6 t_Table2_c36_13

private theorem ok_Table2_c36_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300060826c09962980860a2680882088 9 t_Table2_c36_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8100000004409962980860a2680882088)
    (m2 := 0x100000004409140100860a2680882088)
    (m3 := 0x10000000440914010084020600882088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_6 ok_Table2_c36_13

private def t_Table2_c36_15 : NatCert :=
  (.leaf [0x5301171913290430260236185e7c04372102203e02])

private theorem ok_Table2_c36_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100000004008000040c1024303880000 8 t_Table2_c36_15 = true := by
  decide

private def t_Table2_c36_16 : NatCert :=
  (.leaf [0x184c027a405e7c0453011917132904373802500802])

private theorem ok_Table2_c36_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x14000000400910010180020003880100 8 t_Table2_c36_16 = true := by
  decide

private def t_Table2_c36_17 : NatCert :=
  (.leaf [0x50264a5a044468726204404c5e300408360e18047a807c03222102141302, 0x2c3e323804])

private theorem ok_Table2_c36_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114040104440114114145104601184100 8 t_Table2_c36_17 = true := by
  decide

private def t_Table2_c36_18 : NatCert :=
  (.leaf [
    0x14180e033608723004685e4c62047a807c033721021719132904,
    0x3e383222042c54265a04504a444004])

private theorem ok_Table2_c36_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140401044411141141c5124603984100 9 t_Table2_c36_18 = true := by
  decide

private def t_Table2_c36_19 : NatCert :=
  .branch 83 t_Table2_c36_17 t_Table2_c36_18

private theorem ok_Table2_c36_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140401044419141141c5124603984100 9 t_Table2_c36_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1140401044401141141c5124603984100)
    (m2 := 0x114040104440114114145104603984100)
    (m3 := 0x114040104440114114145104601184100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_17 ok_Table2_c36_18

private def t_Table2_c36_20 : NatCert :=
  .branch 32 t_Table2_c36_16 t_Table2_c36_19

private theorem ok_Table2_c36_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140401044419141141c5124703984100 9 t_Table2_c36_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1140401044419141141c0020003880100)
    (m2 := 0x114040104440910010180020003880100)
    (m3 := 0x114000000400910010180020003880100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_16 ok_Table2_c36_19

private def t_Table2_c36_21 : NatCert :=
  .branch 86 t_Table2_c36_15 t_Table2_c36_20

private theorem ok_Table2_c36_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1140401044459141141c5124703984100 9 t_Table2_c36_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1140400004008000141c5124703984100)
    (m2 := 0x100000004008000040c1024303984100)
    (m3 := 0x100000004008000040c1024303880000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_15 ok_Table2_c36_20

private def t_Table2_c36_22 : NatCert :=
  (.leaf [0x264a5403305a36080445490220447262044f3102213f5d03])

private theorem ok_Table2_c36_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x40004241086308043004300000100 8 t_Table2_c36_22 = true := by
  decide

private def t_Table2_c36_23 : NatCert :=
  (.leaf [0x26300220547244045a36081804626102175d2903133102])

private theorem ok_Table2_c36_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x40006241000100043024101880100 8 t_Table2_c36_23 = true := by
  decide

private def t_Table2_c36_24 : NatCert :=
  (.leaf [0x3001544a0245015a08361804030d025b3f5d037244206204178302])

private theorem ok_Table2_c36_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8000400042c1004308041000101802108 8 t_Table2_c36_24 = true := by
  decide

private def t_Table2_c36_25 : NatCert :=
  (.leaf [0x4a01082630035a5436180445014f070244726203173f5d037d3702])

private theorem ok_Table2_c36_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x200400042410843080c1004001800180 8 t_Table2_c36_25 = true := by
  decide

private def t_Table2_c36_26 : NatCert :=
  (.leaf [0x433f451b04130d4f0704535d29032b7d678304616202444a02171802, 0x035b213704])

private theorem ok_Table2_c36_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200000862808843880800a0209882088 8 t_Table2_c36_26 = true := by
  decide

private def t_Table2_c36_27 : NatCert :=
  (.leaf [
    0x130d0307042b677d830417535d290454264a0344207262045a08361804,
    0x4f2131035b376103431b3f4504])

private theorem ok_Table2_c36_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18843880c20a4309882188 9 t_Table2_c36_27 = true := by
  decide

private def t_Table2_c36_28 : NatCert :=
  .branch 48 t_Table2_c36_26 t_Table2_c36_27

private theorem ok_Table2_c36_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18843880c30a4309882188 9 t_Table2_c36_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400862c18843880800a0209882188)
    (m2 := 0x8200400862808843880800a0209882088)
    (m3 := 0x8200000862808843880800a0209882088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_26 ok_Table2_c36_27

private def t_Table2_c36_29 : NatCert :=
  .branch 31 t_Table2_c36_25 t_Table2_c36_28

private theorem ok_Table2_c36_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18843880c30a4389882188 9 t_Table2_c36_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400862c18843880c1004001800188)
    (m2 := 0x8200400862c10843080c1004001800180)
    (m3 := 0x8200400042410843080c1004001800180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_25 ok_Table2_c36_28

private def t_Table2_c36_30 : NatCert :=
  .branch 37 t_Table2_c36_24 t_Table2_c36_29

private theorem ok_Table2_c36_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18843880c30a6389882188 9 t_Table2_c36_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400862c1884388041000101802188)
    (m2 := 0x8200400862c1004308041000101802108)
    (m3 := 0x8000400042c1004308041000101802108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_24 ok_Table2_c36_29

private def t_Table2_c36_31 : NatCert :=
  .branch 73 t_Table2_c36_23 t_Table2_c36_30

private theorem ok_Table2_c36_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18863880c30a6389882188 9 t_Table2_c36_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400862410001000430a6389882188)
    (m2 := 0x800040006241000100043024101882188)
    (m3 := 0x40006241000100043024101880100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_23 ok_Table2_c36_30

private def t_Table2_c36_32 : NatCert :=
  .branch 25 t_Table2_c36_22 t_Table2_c36_31

private theorem ok_Table2_c36_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8200400862c18863880c30a638b882188 9 t_Table2_c36_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400862c18863880c3004300000108)
    (m2 := 0x8200400862c1886308043004300000100)
    (m3 := 0x820040004241086308043004300000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_22 ok_Table2_c36_31

private def t_Table2_c36_33 : NatCert :=
  (.leaf [0x44015430365a0472080e6e04146202807c024549024f31023f5d02])

private theorem ok_Table2_c36_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110044004241082308043000000104100 8 t_Table2_c36_33 = true := by
  decide

private def t_Table2_c36_34 : NatCert :=
  (.leaf [
    0x2c72380e045680624c045e36407c044f49450332303103213f5d03,
    0x204a54440426086e680450143e5a04])

private theorem ok_Table2_c36_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11004410464519631c147104300104100 9 t_Table2_c36_34 = true := by
  decide

private def t_Table2_c36_35 : NatCert :=
  .branch 34 t_Table2_c36_33 t_Table2_c36_34

private theorem ok_Table2_c36_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11004410464519631c147104700104100 9 t_Table2_c36_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x11004410464519631c143000000104100)
    (m2 := 0x110044104641082308043000000104100)
    (m3 := 0x110044004241082308043000000104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_33 ok_Table2_c36_34

private def t_Table2_c36_36 : NatCert :=
  (.leaf [0x30014c2202140e02185e367c045d173f035b136103])

private theorem ok_Table2_c36_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000002680010008041000401984000 8 t_Table2_c36_36 = true := by
  decide

private def t_Table2_c36_37 : NatCert :=
  (.leaf [0x4c015d17023f45430340185e7c04500802615b1303563802])

private theorem ok_Table2_c36_37 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10000002684110298100000001880100 8 t_Table2_c36_37 = true := by
  decide

private def t_Table2_c36_38 : NatCert :=
  (.leaf [0x26146238044a3e68220432086e0e044c30023f5b5d0317130261454303, 0x50565a03])

private theorem ok_Table2_c36_38 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x41062c411428c105004400984100 8 t_Table2_c36_38 = true := by
  decide

private def t_Table2_c36_39 : NatCert :=
  (.leaf [
    0x08140e1804365472300456624c80043f5b5d0317130261454303,
    0x4a505a2604323e382204406e685e04])

private theorem ok_Table2_c36_39 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1000441066c511429c145004401984100 9 t_Table2_c36_39 = true := by
  decide

private def t_Table2_c36_40 : NatCert :=
  .branch 124 t_Table2_c36_38 t_Table2_c36_39

private theorem ok_Table2_c36_40 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1100441066c511429c145004401984100 9 t_Table2_c36_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x41066c511429c145004401984100)
    (m2 := 0x41062c411429c145004401984100)
    (m3 := 0x41062c411428c105004401984100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_38 ok_Table2_c36_39

private def t_Table2_c36_41 : NatCert :=
  .branch 32 t_Table2_c36_37 t_Table2_c36_40

private theorem ok_Table2_c36_41 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1100441066c511429c145004501984100 9 t_Table2_c36_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1100441066c511429c140000001880100)
    (m2 := 0x1100441066c4110298100000001880100)
    (m3 := 0x110000002684110298100000001880100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_37 ok_Table2_c36_40

private def t_Table2_c36_42 : NatCert :=
  .branch 68 t_Table2_c36_36 t_Table2_c36_41

private theorem ok_Table2_c36_42 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1100441066c511439c145004501984100 9 t_Table2_c36_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x1100441066c0010008041004501984100)
    (m2 := 0x110000002680010008041000401984100)
    (m3 := 0x10000002680010008041000401984000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_36 ok_Table2_c36_41

private def t_Table2_c36_43 : NatCert :=
  (.leaf [
    0x490d03070417535d29047d4f138304404c4a035e18547c0468627203,
    0x251f6761045b2137033f431b4504])

private theorem ok_Table2_c36_43 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830040186681896298080022289882088 9 t_Table2_c36_43 = true := by
  decide

private def t_Table2_c36_44 : NatCert :=
  (.leaf [0x40187c5e044c8002172902560e02723e025d6102133102])

private theorem ok_Table2_c36_44 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110040002604010014002020001884000 8 t_Table2_c36_44 = true := by
  decide

private def t_Table2_c36_45 : NatCert :=
  (.leaf [0x4f211b450413310307045b1f678304175d5329040d0e02185e7c034c5602, 0x7d37614304])

private theorem ok_Table2_c36_45 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830000082684890280082020289886088 8 t_Table2_c36_45 = true := by
  decide

private def t_Table2_c36_46 : NatCert :=
  (.leaf [
    0x134f7d8304670307031f0d532904407c185e044c8002560e7203,
    0x175d3f035b2131370443611b4504])

private theorem ok_Table2_c36_46 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930040082684890298082020289886088 9 t_Table2_c36_46 = true := by
  decide

private def t_Table2_c36_47 : NatCert :=
  .branch 62 t_Table2_c36_45 t_Table2_c36_46

private theorem ok_Table2_c36_47 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93004008268489029c082020289886088 9 t_Table2_c36_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930040082684890280082020289886088)
    (m2 := 0x930000082684890280082020289886088)
    (m3 := 0x830000082684890280082020289886088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_45 ok_Table2_c36_46

private def t_Table2_c36_48 : NatCert :=
  .branch 73 t_Table2_c36_44 t_Table2_c36_47

private theorem ok_Table2_c36_48 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x93004008268489229c082020289886088 9 t_Table2_c36_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930040082604010014002020289886088)
    (m2 := 0x910040002604010014002020001886088)
    (m3 := 0x110040002604010014002020001884000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_44 ok_Table2_c36_47

private def t_Table2_c36_49 : NatCert :=
  (.leaf [
    0x433f451b0418405e4c04310d030704175d53290449675b83047d7c02,
    0x4f1361250456500803373802])

private theorem ok_Table2_c36_49 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830000082684992298182022009882188 9 t_Table2_c36_49 = true := by
  decide

private def t_Table2_c36_50 : NatCert :=
  (.leaf [0x13310262610240684c2204722c0e6e04085a1430045d1729035e18367c04, 0x5654500344803e3804])

private theorem ok_Table2_c36_50 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110044106645110114143120401984100 9 t_Table2_c36_50 = true := by
  decide

private def t_Table2_c36_51 : NatCert :=
  (.leaf [
    0x213f451b04143002130d030704175d532904365e187c045b1f678304,
    0x31434f037d25613704806202])

private theorem ok_Table2_c36_51 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300000866808802880c3022289982088 9 t_Table2_c36_51 = true := by
  decide

private def t_Table2_c36_52 : NatCert :=
  (.leaf [
    0x5b21034504677d83033f17295d044c402203686e080362148003,
    0x13251f0361431b37044f310d0704])

private theorem ok_Table2_c36_52 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x920004186280090298082022688982188 9 t_Table2_c36_52 = true := by
  decide

private def t_Table2_c36_53 : NatCert :=
  (.leaf [
    0x50145a03185e402204130d030704175d5329044c80025b1f678304,
    0x31214f037d25613704433f451b04])

private theorem ok_Table2_c36_53 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200000826c0990298082022689982088 9 t_Table2_c36_53 = true := by
  decide

private def t_Table2_c36_54 : NatCert :=
  (.leaf [0x1f67030368564c22042c0e6e0308145a3004175d2903405e187c04, 0x36383703803e446204])

private theorem ok_Table2_c36_54 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x1100041846440101141c1120481904108 9 t_Table2_c36_54 = true := by
  decide

private def t_Table2_c36_55 : NatCert :=
  (.leaf [0x07015a3014030e3602086e4403033f020d17295304318302807c02])

private theorem ok_Table2_c36_55 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x910004000040800108043020000906188 8 t_Table2_c36_55 = true := by
  decide

private def t_Table2_c36_56 : NatCert :=
  (.leaf [0x4056684c04803e4438045e36187c040807023f032103170d295304318302, 0x502c0e6e045a143003])

private theorem ok_Table2_c36_56 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91000410044491011c143120201906188 9 t_Table2_c36_56 = true := by
  decide

private def t_Table2_c36_57 : NatCert :=
  .branch 34 t_Table2_c36_55 t_Table2_c36_56

private theorem ok_Table2_c36_57 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x91000410044491011c143120601906188 9 t_Table2_c36_57 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x91000410044491011c143020000906188)
    (m2 := 0x910004100440800108043020000906188)
    (m3 := 0x910004000040800108043020000906188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_55 ok_Table2_c36_56

private def t_Table2_c36_58 : NatCert :=
  (.leaf [0x5e224c1804562c380e0408365a30044367023f211b4504807c025d5302, 0x40683e034450626e04])

private theorem ok_Table2_c36_58 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11000418464491039c141100609004100 9 t_Table2_c36_58 = true := by
  decide

private def t_Table2_c36_59 : NatCert :=
  (.leaf [0x31030703431b450317535d2904677d83030d0e02085a2c031438628004, 0x1f2502375b2103])

private theorem ok_Table2_c36_59 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9200000842c0800280182122288906188 9 t_Table2_c36_59 = true := by
  decide

private def t_Table2_c36_60 : NatCert :=
  (.leaf [0x08686e034c3002310d030704175d532904671f5b83045e187c03, 0x505a02437d2503213f451b04])

private theorem ok_Table2_c36_60 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300041806c0910288003022289802188 9 t_Table2_c36_60 = true := by
  decide

private def t_Table2_c36_61 : NatCert :=
  (.leaf [
    0x502c0e6e04085a143004310d030704175d5329045b671f83045e36187c04,
    0x803e44620443257d3704213f451b0468564c2204])

private theorem ok_Table2_c36_61 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041846c491038c0c3122689906188 10 t_Table2_c36_61 = true := by
  decide

private def t_Table2_c36_62 : NatCert :=
  .branch 56 t_Table2_c36_60 t_Table2_c36_61

private theorem ok_Table2_c36_62 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041846c491038c1c3122689906188 10 t_Table2_c36_62 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300041846c4910288003022689906188)
    (m2 := 0x9300041806c0910288003022289802188)
    (m3 := 0x8300041806c0910288003022289802188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_60 ok_Table2_c36_61

private def t_Table2_c36_63 : NatCert :=
  .branch 64 t_Table2_c36_59 t_Table2_c36_62

private theorem ok_Table2_c36_63 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041846c491039c1c3122689906188 10 t_Table2_c36_63 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300041846c4800280182122689906188)
    (m2 := 0x9300000842c0800280182122288906188)
    (m3 := 0x9200000842c0800280182122288906188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_59 ok_Table2_c36_62

private def t_Table2_c36_64 : NatCert :=
  .branch 19 t_Table2_c36_58 t_Table2_c36_63

private theorem ok_Table2_c36_64 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041846c491039c1c3122689986188 10 t_Table2_c36_64 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300041846c491039c1c3120609004100)
    (m2 := 0x9300041846c491039c141100609004100)
    (m3 := 0x93000418464491039c141100609004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_58 ok_Table2_c36_63

private def t_Table2_c36_65 : NatCert :=
  .branch 97 t_Table2_c36_57 t_Table2_c36_64

private theorem ok_Table2_c36_65 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041866c491039c1c3122689986188 10 t_Table2_c36_65 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93000410044491039c1c3122689986188)
    (m2 := 0x91000410044491011c143122689986188)
    (m3 := 0x91000410044491011c143120601906188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_57 ok_Table2_c36_64

private def t_Table2_c36_66 : NatCert :=
  .branch 79 t_Table2_c36_54 t_Table2_c36_65

private theorem ok_Table2_c36_66 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300041866c499039c1c3122689986188 10 t_Table2_c36_66 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300041846440101141c3122689986188)
    (m2 := 0x1100041846440101141c1120481986188)
    (m3 := 0x1100041846440101141c1120481904108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_54 ok_Table2_c36_65

private def t_Table2_c36_67 : NatCert :=
  .branch 114 t_Table2_c36_53 t_Table2_c36_66

private theorem ok_Table2_c36_67 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c499039c1c3122689986188 10 t_Table2_c36_67 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200000826c499039c1c3122689986188)
    (m2 := 0x9200000826c09902981c3122689986188)
    (m3 := 0x9200000826c0990298082022689986188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_53 ok_Table2_c36_66

private def t_Table2_c36_68 : NatCert :=
  .branch 84 t_Table2_c36_52 t_Table2_c36_67

private theorem ok_Table2_c36_68 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599039c1c3122689986188 10 t_Table2_c36_68 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93004418628009029c1c3122689986188)
    (m2 := 0x920004186280090298082022689986188)
    (m3 := 0x920004186280090298082022688982188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_52 ok_Table2_c36_67

private def t_Table2_c36_69 : NatCert :=
  .branch 74 t_Table2_c36_51 t_Table2_c36_68

private theorem ok_Table2_c36_69 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599439c1c3122689986188 10 t_Table2_c36_69 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866808802880c3122689986188)
    (m2 := 0x9300000866808802880c3022289986188)
    (m3 := 0x9300000866808802880c3022289982088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_51 ok_Table2_c36_68

private def t_Table2_c36_70 : NatCert :=
  .branch 73 t_Table2_c36_50 t_Table2_c36_69

private theorem ok_Table2_c36_70 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c3122689986188 10 t_Table2_c36_70 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930044186645110114143122689986188)
    (m2 := 0x910044106645110114143120401986188)
    (m3 := 0x110044106645110114143120401984100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_50 ok_Table2_c36_69

private def t_Table2_c36_71 : NatCert :=
  .branch 32 t_Table2_c36_49 t_Table2_c36_70

private theorem ok_Table2_c36_71 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c3122789986188 10 t_Table2_c36_71 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866c599639c1c2022009882188)
    (m2 := 0x9300441866c4992298182022009882188)
    (m3 := 0x930000082684992298182022009882188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_49 ok_Table2_c36_70

private def t_Table2_c36_72 : NatCert :=
  .branch 38 t_Table2_c36_48 t_Table2_c36_71

private theorem ok_Table2_c36_72 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c3126789986188 10 t_Table2_c36_72 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866c599639c082020289886188)
    (m2 := 0x93004418668489229c082020289886088)
    (m3 := 0x93004008268489229c082020289886088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_48 ok_Table2_c36_71

private def t_Table2_c36_73 : NatCert :=
  .branch 50 t_Table2_c36_43 t_Table2_c36_72

private theorem ok_Table2_c36_73 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c7126789986188 10 t_Table2_c36_73 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866c5996298080022289986188)
    (m2 := 0x930044186681896298080022289882088)
    (m3 := 0x830040186681896298080022289882088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_43 ok_Table2_c36_72

private def t_Table2_c36_74 : NatCert :=
  .branch 43 t_Table2_c36_42 t_Table2_c36_73

private theorem ok_Table2_c36_74 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c71a6789986188 10 t_Table2_c36_74 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866c599639c145004501986188)
    (m2 := 0x9300441866c511439c145004501984100)
    (m3 := 0x1100441066c511439c145004501984100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_42 ok_Table2_c36_73

private def t_Table2_c36_75 : NatCert :=
  .branch 25 t_Table2_c36_35 t_Table2_c36_74

private theorem ok_Table2_c36_75 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300441866c599639c1c71a678b986188 10 t_Table2_c36_75 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9300441866c599639c1c7104700104108)
    (m2 := 0x9300441866c599631c147104700104100)
    (m3 := 0x93004410464519631c147104700104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_35 ok_Table2_c36_74

private def t_Table2_c36_76 : NatCert :=
  .branch 122 t_Table2_c36_32 t_Table2_c36_75

private theorem ok_Table2_c36_76 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9340441866c599639c1c71a678b986188 10 t_Table2_c36_76 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8200400866c599639c1c71a678b986188)
    (m2 := 0x8200400862c188639c1c71a678b986188)
    (m3 := 0x8200400862c18863880c30a638b986188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_32 ok_Table2_c36_75

private def t_Table2_c36_77 : NatCert :=
  .branch 109 t_Table2_c36_21 t_Table2_c36_76

private theorem ok_Table2_c36_77 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9340461866c599639c1c71a678b986188 10 t_Table2_c36_77 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x91404010444599639c1c71a678b986188)
    (m2 := 0x1140401044459141141c71a678b986188)
    (m3 := 0x1140401044459141141c5124703986188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_21 ok_Table2_c36_76

private def t_Table2_c36_78 : NatCert :=
  .branch 26 t_Table2_c36_14 t_Table2_c36_77

private theorem ok_Table2_c36_78 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9340461866c599639c1c71a678f986188 10 t_Table2_c36_78 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9340461866c599639c1c70a2680882088)
    (m2 := 0x9340461866c59962980860a2680882088)
    (m3 := 0x9340060826c09962980860a2680882088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_14 ok_Table2_c36_77

private def t_Table2_c36_79 : NatCert :=
  .branch 92 t_Table2_c36_5 t_Table2_c36_78

private theorem ok_Table2_c36_79 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9340461867c599639c1c71a678f986188 10 t_Table2_c36_79 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x93404208200188239c1c71a678f986188)
    (m2 := 0x8300020820018823880c31a678f986188)
    (m3 := 0x8300020820018823880c31a628b882188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_5 ok_Table2_c36_78

private def t_Table2_c36_80 : NatCert :=
  .branch 120 t_Table2_c36_4 t_Table2_c36_79

private theorem ok_Table2_c36_80 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9350461867c599639c1c71a678f986188 10 t_Table2_c36_80 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9200020867c599639c1c71a678f986188)
    (m2 := 0x92000208268489229c1c71a678f986188)
    (m3 := 0x9200020826848922981821a268f986188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c36_4 ok_Table2_c36_79

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_36`. -/
theorem Table2_132_chunk_36 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9350461867c599639c1c71a678f986188 10 c = true :=
  ⟨t_Table2_c36_80, ok_Table2_c36_80⟩

end ForbiddenDifferences
