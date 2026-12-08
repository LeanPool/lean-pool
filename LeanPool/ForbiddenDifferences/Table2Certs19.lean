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
# Branch-and-Bound Certificates for Table2 (Part 19)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c42_0 : NatCert :=
  (.leaf [0x38013001365e18033719027c80021a722068045f6302])

private theorem ok_Table2_c42_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x110040108c000000001c1000107000000 8 t_Table2_c42_0 = true := by
  decide

private def t_Table2_c42_1 : NatCert :=
  (.leaf [0x23215d3f04576345470405030f09041d41195f0430015e361803726802, 0x39372d2704])

private theorem ok_Table2_c42_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x40108e08000a282c1208a23008228 8 t_Table2_c42_1 = true := by
  decide

private def t_Table2_c42_2 : NatCert :=
  (.leaf [
    0x05030f09041d19415f043937380330011a72206804365e187c04,
    0x212d3f0323575d47044563277f04])

private theorem ok_Table2_c42_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90040108e08000a283c1208b27008228 9 t_Table2_c42_2 = true := by
  decide

private def t_Table2_c42_3 : NatCert :=
  .branch 128 t_Table2_c42_1 t_Table2_c42_2

private theorem ok_Table2_c42_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190040108e08000a283c1208b27008228 9 t_Table2_c42_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x40108e08000a283c1208b27008228)
    (m2 := 0x40108e08000a283c1208b27008228)
    (m3 := 0x40108e08000a282c1208b27008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_1 ok_Table2_c42_2

private def t_Table2_c42_4 : NatCert :=
  .branch 75 t_Table2_c42_0 t_Table2_c42_3

private theorem ok_Table2_c42_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190040108e08008a283c1208b27008228 9 t_Table2_c42_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x190040108c000000001c1208b27008228)
    (m2 := 0x110040108c000000001c1000107008228)
    (m3 := 0x110040108c000000001c1000107000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_0 ok_Table2_c42_3

private def t_Table2_c42_5 : NatCert :=
  (.leaf [
    0x5d23213f045163574704050f0309043727397f0440185e7c0441191d5f04,
    0x4544025c628014044b4c02])

private theorem ok_Table2_c42_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19000000cf08218b38280008a23108228 9 t_Table2_c42_5 = true := by
  decide

private def t_Table2_c42_6 : NatCert :=
  (.leaf [
    0x4527637f04231d195f047a4c023739380374560803405e187c04,
    0x57415d47044b510f09042d05033f04])

private theorem ok_Table2_c42_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x94100008e0c218a38380208823008328 9 t_Table2_c42_6 = true := by
  decide

private def t_Table2_c42_7 : NatCert :=
  (.leaf [
    0x085a30036345277f04515d5747042d0f030904405e187c0441191d5f04,
    0x4b4c02686e0205233f2104])

private theorem ok_Table2_c42_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90004108e48218a38001208a23008328 9 t_Table2_c42_7 = true := by
  decide

private def t_Table2_c42_8 : NatCert :=
  (.leaf [
    0x14325a30044527397f046351574704370f0309041d41195f04807c02,
    0x4b232d033654180e045d05213f04])

private theorem ok_Table2_c42_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x190000008a49208a282c5208a2310c228 9 t_Table2_c42_8 = true := by
  decide

private def t_Table2_c42_9 : NatCert :=
  (.leaf [0x62443e800436545a300432742622045e40187c041937025f6302, 0x14011a567208045c7a6e0e04])

private theorem ok_Table2_c42_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x11414400cd450001140c5004407104100 9 t_Table2_c42_9 = true := by
  decide

private def t_Table2_c42_10 : NatCert :=
  (.leaf [0x3945637f0403050f09041d41195f0430015e36187c04266e023f3e02, 0x2d3727210451235d4704])

private theorem ok_Table2_c42_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90004008e00200a2c2c120ca23008228 9 t_Table2_c42_10 = true := by
  decide

private def t_Table2_c42_11 : NatCert :=
  (.leaf [0x37390f7f0423570547041d19415f0445440230013654187c0408267403, 0x512d2709040363213f04])

private theorem ok_Table2_c42_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90100008809200b282c120ca23008328 9 t_Table2_c42_11 = true := by
  decide

private def t_Table2_c42_12 : NatCert :=
  (.leaf [
    0x1a148062040826325a040f050309043727397f04515d574704231d195f04,
    0x2d016345210354720e03])

private theorem ok_Table2_c42_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x18004000ca49200a0028420ca2610c328 9 t_Table2_c42_12 = true := by
  decide

private def t_Table2_c42_13 : NatCert :=
  (.leaf [0x14265a300432807a3e04744a4c03545e187c0403370f09047f456303, 0x081a360e044472626e04])

private theorem ok_Table2_c42_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400c4410143040c500400510c308 9 t_Table2_c42_13 = true := by
  decide

private def t_Table2_c42_14 : NatCert :=
  (.leaf [0x575d47050439457f27043741195f04803e62037a224c035e7c5403, 0x631d02510f02212d033f04])

private theorem ok_Table2_c42_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19400000ce09210a2c280208622008028 9 t_Table2_c42_14 = true := by
  decide

private def t_Table2_c42_15 : NatCert :=
  (.leaf [0x3214265a0472446e4a045e4c30035436187c0422210237195f03053902, 0x1a3e806204747a0e03])

private theorem ok_Table2_c42_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114144004c410141042c5004607104020 9 t_Table2_c42_15 = true := by
  decide

private def t_Table2_c42_16 : NatCert :=
  (.leaf [0x0f37397f04052d0309041d19415f045e7c027a804c03180e023e7202, 0x5d3f21035745634704])

private theorem ok_Table2_c42_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x194040008e08010a2c28020022300c228 9 t_Table2_c42_16 = true := by
  decide

private def t_Table2_c42_17 : NatCert :=
  (.leaf [0x4563213f0437032709041d19474104441a023e801432040e724a03, 0x2d05020f57397f04])

private theorem ok_Table2_c42_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x180040008008004b2c28420822610c228 9 t_Table2_c42_17 = true := by
  decide

private def t_Table2_c42_18 : NatCert :=
  (.leaf [0x032d09270439635d3f043741195f040f0e02185a0236547230044a2202, 0x2105021d57454704])

private theorem ok_Table2_c42_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x40008a49004a282c120862300c228 9 t_Table2_c42_18 = true := by
  decide

private def t_Table2_c42_19 : NatCert :=
  (.leaf [
    0x2d03270904575d05470432145a3004747a4c22041836547c041d19415f04,
    0x44623e1a04370f397f044563213f044a720e6e04])

private theorem ok_Table2_c42_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9414400ca49014b2c2c520862710c228 10 t_Table2_c42_19 = true := by
  decide

private def t_Table2_c42_20 : NatCert :=
  .branch 128 t_Table2_c42_18 t_Table2_c42_19

private theorem ok_Table2_c42_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ca49014b2c2c520862710c228 10 t_Table2_c42_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4000ca49014b2c2c520862710c228)
    (m2 := 0x40008a49004b2c2c520862710c228)
    (m3 := 0x40008a49004a282c120862710c228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_18 ok_Table2_c42_19

private def t_Table2_c42_21 : NatCert :=
  .branch 94 t_Table2_c42_17 t_Table2_c42_20

private theorem ok_Table2_c42_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49014b2c2c520862710c228 10 t_Table2_c42_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194140008008004b2c2c520862710c228)
    (m2 := 0x180040008008004b2c28420862710c228)
    (m3 := 0x180040008008004b2c28420822610c228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_17 ok_Table2_c42_20

private def t_Table2_c42_22 : NatCert :=
  .branch 38 t_Table2_c42_16 t_Table2_c42_21

private theorem ok_Table2_c42_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49014b2c2c520c62710c228 10 t_Table2_c42_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414400ce49014b2c28020022300c228)
    (m2 := 0x19414400ce08010a2c28020022300c228)
    (m3 := 0x194040008e08010a2c28020022300c228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_16 ok_Table2_c42_21

private def t_Table2_c42_23 : NatCert :=
  .branch 81 t_Table2_c42_15 t_Table2_c42_22

private theorem ok_Table2_c42_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49214b2c2c520c62710c228 10 t_Table2_c42_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194144004c410141042c520c62710c228)
    (m2 := 0x114144004c410141042c500460710c228)
    (m3 := 0x114144004c410141042c5004607104020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_15 ok_Table2_c42_22

private def t_Table2_c42_24 : NatCert :=
  .branch 8 t_Table2_c42_14 t_Table2_c42_23

private theorem ok_Table2_c42_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49214b2c2c520c62710c328 10 t_Table2_c42_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414400ce49214b2c2c520c622008028)
    (m2 := 0x19414400ce49214b2c280208622008028)
    (m3 := 0x19414400ce09210a2c280208622008028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_14 ok_Table2_c42_23

private def t_Table2_c42_25 : NatCert :=
  .branch 35 t_Table2_c42_13 t_Table2_c42_24

private theorem ok_Table2_c42_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49214b2c2c520ce2710c328 10 t_Table2_c42_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414400ce49214b2c2c500400510c328)
    (m2 := 0x19414400ce410143040c500400510c308)
    (m3 := 0x19414400c4410143040c500400510c308) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_13 ok_Table2_c42_24

private def t_Table2_c42_26 : NatCert :=
  .branch 64 t_Table2_c42_12 t_Table2_c42_25

private theorem ok_Table2_c42_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400ce49214b3c2c520ce2710c328 10 t_Table2_c42_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414400ce49200a0028420ce2710c328)
    (m2 := 0x19404000ca49200a0028420ca2610c328)
    (m3 := 0x18004000ca49200a0028420ca2610c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_12 ok_Table2_c42_25

private def t_Table2_c42_27 : NatCert :=
  .branch 92 t_Table2_c42_11 t_Table2_c42_26

private theorem ok_Table2_c42_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400cf49214b3c2c520ce2710c328 10 t_Table2_c42_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194140008809200b3c2c520ce2710c328)
    (m2 := 0x90100008809200b282c120ce2710c328)
    (m3 := 0x90100008809200b282c120ca23008328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_11 ok_Table2_c42_26

private def t_Table2_c42_28 : NatCert :=
  .branch 86 t_Table2_c42_10 t_Table2_c42_27

private theorem ok_Table2_c42_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400cf4d214b3c2c520ce2710c328 10 t_Table2_c42_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194144008e00200a3c2c520ce2710c328)
    (m2 := 0x90004008e00200a2c2c120ca2710c328)
    (m3 := 0x90004008e00200a2c2c120ca23008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_10 ok_Table2_c42_27

private def t_Table2_c42_29 : NatCert :=
  .branch 75 t_Table2_c42_9 t_Table2_c42_28

private theorem ok_Table2_c42_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414400cf4d21cb3c2c520ce2710c328 10 t_Table2_c42_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414400cd450001140c520ce2710c328)
    (m2 := 0x11414400cd450001140c500440710c328)
    (m3 := 0x11414400cd450001140c5004407104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_9 ok_Table2_c42_28

private def t_Table2_c42_30 : NatCert :=
  .branch 104 t_Table2_c42_8 t_Table2_c42_29

private theorem ok_Table2_c42_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d21cb3c2c520ce2710c328 10 t_Table2_c42_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x190000008a4921cb3c2c520ce2710c328)
    (m2 := 0x190000008a49208a282c520ce2710c328)
    (m3 := 0x190000008a49208a282c5208a2310c328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_8 ok_Table2_c42_29

private def t_Table2_c42_31 : NatCert :=
  .branch 56 t_Table2_c42_7 t_Table2_c42_30

private theorem ok_Table2_c42_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d21cb3c3c520ce2710c328 10 t_Table2_c42_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414410cf4d218a38001208e2710c328)
    (m2 := 0x194144108e48218a38001208a23008328)
    (m3 := 0x90004108e48218a38001208a23008328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_7 ok_Table2_c42_30

private def t_Table2_c42_32 : NatCert :=
  .branch 32 t_Table2_c42_6 t_Table2_c42_31

private theorem ok_Table2_c42_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d21cb3c3c520cf2710c328 10 t_Table2_c42_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414410cf4d21cb3c3c0208823008328)
    (m2 := 0x19414410cf4c218a38380208823008328)
    (m3 := 0x194100008e0c218a38380208823008328) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_6 ok_Table2_c42_31

private def t_Table2_c42_33 : NatCert :=
  .branch 44 t_Table2_c42_5 t_Table2_c42_32

private theorem ok_Table2_c42_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d21cb3c3c530cf2710c328 10 t_Table2_c42_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x19414410cf4d21cb38280008a2310c328)
    (m2 := 0x19414410cf08218b38280008a23108228)
    (m3 := 0x19000000cf08218b38280008a23108228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_5 ok_Table2_c42_32

private def t_Table2_c42_34 : NatCert :=
  .branch 80 t_Table2_c42_4 t_Table2_c42_33

private theorem ok_Table2_c42_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d31cb3c3c530cf2710c328 10 t_Table2_c42_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x194144108e08008a283c530cf2710c328)
    (m2 := 0x190040108e08008a283c1208b2710c328)
    (m3 := 0x190040108e08008a283c1208b27008228) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c42_4 ok_Table2_c42_33

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_42`. -/
theorem Table2_132_chunk_42 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x19414410cf4d31cb3c3c530cf2710c328 10 c = true :=
  ⟨t_Table2_c42_34, ok_Table2_c42_34⟩

private def t_Table2_c43_0 : NatCert :=
  (.leaf [
    0x404c5e180453577b810463456d27045d3f0b05047a7c76037149435f04,
    0x5674085004393802514b2d6704])

private theorem ok_Table2_c43_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x21c522088e0cb1a298300208001000920 9 t_Table2_c43_0 = true := by
  decide

private def t_Table2_c43_1 : NatCert :=
  (.leaf [
    0x450b2127044943715f045d5c02806244034c5e4018047c787603,
    0x6367516d0457537b8104393f4b0504])

private theorem ok_Table2_c43_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31942208cf08a1a398200008201000820 9 t_Table2_c43_1 = true := by
  decide

private def t_Table2_c43_2 : NatCert :=
  (.leaf [0x39577b810451456d27045d210b05045343715f04224c5e40045680381a04, 0x3f63024b67492d04])

private theorem ok_Table2_c43_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x308022088e0ca1a298300208604000820 9 t_Table2_c43_2 = true := by
  decide

private def t_Table2_c43_3 : NatCert :=
  (.leaf [0x2201685c6203746e3208047a4c807604715f0257012701])

private theorem ok_Table2_c43_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x104524104908010000004008400000100 8 t_Table2_c43_3 = true := by
  decide

private def t_Table2_c43_4 : NatCert :=
  (.leaf [
    0x5d210b05042240025c6862034971435f047a4c807604746e320804,
    0x6327456d044b2d51670439577b8104])

private theorem ok_Table2_c43_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30c52618cb0821a290204208600000920 9 t_Table2_c43_4 = true := by
  decide

private def t_Table2_c43_5 : NatCert :=
  .branch 63 t_Table2_c43_3 t_Table2_c43_4

private theorem ok_Table2_c43_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30c52618cb0821a298204208600000920 9 t_Table2_c43_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30c52618cb08010000004008600000920)
    (m2 := 0x30c524104908010000004008400000120)
    (m3 := 0x104524104908010000004008400000100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_3 ok_Table2_c43_4

private def t_Table2_c43_6 : NatCert :=
  (.leaf [0x39634581044b512d2704215d0b05045e367c180430760253717b5f04, 0x266e023f3e026d43496704])

private theorem ok_Table2_c43_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218426088e00a0a28c24120c201000820 9 t_Table2_c43_6 = true := by
  decide

private def t_Table2_c43_7 : NatCert :=
  (.leaf [0x3963578104514b2d27043f210b0504367c180353717b5f04307602, 0x2608740345440243496d6704])

private theorem ok_Table2_c43_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218522088808a0a38824120c201000920 9 t_Table2_c43_7 = true := by
  decide

private def t_Table2_c43_8 : NatCert :=
  (.leaf [0x45516d27042d214b05044349715f041a443e035a300236187c03, 0x3f6702395d630b0457537b8104])

private theorem ok_Table2_c43_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218022088a48a0a38c241208205000820 9 t_Table2_c43_8 = true := by
  decide

private def t_Table2_c43_9 : NatCert :=
  (.leaf [0x633f210b04572d4b050445396d27044371495f045150025a3002360e1803, 0x5d537b03])

private theorem ok_Table2_c43_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8022008a48b0a288241208201004820 8 t_Table2_c43_9 = true := by
  decide

private def t_Table2_c43_10 : NatCert :=
  (.leaf [
    0x4b212d050451456d27044943715f04393802320e5003367c18035a307603,
    0x3f5d630b04537b578104])

private theorem ok_Table2_c43_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218422008a48b0a288345208201004820 9 t_Table2_c43_10 = true := by
  decide

private def t_Table2_c43_11 : NatCert :=
  .branch 128 t_Table2_c43_9 t_Table2_c43_10

private theorem ok_Table2_c43_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x318422008a48b0a288345208201004820 9 t_Table2_c43_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8022008a48b0a288345208201004820)
    (m2 := 0x8022008a48b0a288345208201004820)
    (m3 := 0x8022008a48b0a288241208201004820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_9 ok_Table2_c43_10

private def t_Table2_c43_12 : NatCert :=
  (.leaf [0x32365a30046e504462045e4c2218047a80767c04715f02262702535702, 0x081a0272380e4a04])

private theorem ok_Table2_c43_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114464004c4891410014500c405004100 9 t_Table2_c43_12 = true := by
  decide

private def t_Table2_c43_13 : NatCert :=
  (.leaf [0x405e4c3004446e726204081a180e047a807c7604715f02535102222102, 0x26363203505a3e4a04])

private theorem ok_Table2_c43_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x114464004c40b14114045004605004100 9 t_Table2_c43_13 = true := by
  decide

private def t_Table2_c43_14 : NatCert :=
  (.leaf [0x49436d67045e22401804514b2d27046357458104210b05035d537b5f04, 0x4c807a0350265a3204])

private theorem ok_Table2_c43_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30c002088e48b1a29000420c601000820 9 t_Table2_c43_14 = true := by
  decide

private def t_Table2_c43_15 : NatCert :=
  (.leaf [0x432d2703361a180363574581045d210b050453717b5f04807a7c7604, 0x3032025e6202516d6703])

private theorem ok_Table2_c43_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c42208ce08a00280045208205000820 9 t_Table2_c43_15 = true := by
  decide

private def t_Table2_c43_16 : NatCert :=
  (.leaf [0x514b272d04210b05035d575381044349715f0430015a0836180426446203, 0x450163676d03])

private theorem ok_Table2_c43_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x20002208ca48a0a38004120c201000920 9 t_Table2_c43_16 = true := by
  decide

private def t_Table2_c43_17 : NatCert :=
  (.leaf [0x516d27035d635781045371495f047b7c025e22024c30760318360e03, 0x4b672d03210b0503])

private theorem ok_Table2_c43_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x218422088e08a1a000041208601004820 9 t_Table2_c43_17 = true := by
  decide

private def t_Table2_c43_18 : NatCert :=
  (.leaf [0x21450b27045d537b8104572d4b05044971435f04626e02503e2203807602, 0x63516d6704])

private theorem ok_Table2_c43_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30842608ca08b0a284000208600000820 9 t_Table2_c43_18 = true := by
  decide

private def t_Table2_c43_19 : NatCert :=
  (.leaf [0x456d4943045d210b050427260253717b5f04381a80620432080e035a7602, 0x51672d4b0463578103])

private theorem ok_Table2_c43_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x30842208ca48a0a28010420c204004920 9 t_Table2_c43_19 = true := by
  decide

private def t_Table2_c43_20 : NatCert :=
  (.leaf [
    0x621a383e0463574581045d210b050453717b5f045e22184c04807c7603,
    0x32500e6e0426085a30046d434967042d4b512704])

private theorem ok_Table2_c43_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31842608ce48b1a28410520c605004920 10 t_Table2_c43_20 = true := by
  decide

private def t_Table2_c43_21 : NatCert :=
  .branch 64 t_Table2_c43_19 t_Table2_c43_20

private theorem ok_Table2_c43_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31842608ce48b1a29410520c605004920 10 t_Table2_c43_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31842608ce48a0a28010420c605004920)
    (m2 := 0x31842208ca48a0a28010420c204004920)
    (m3 := 0x30842208ca48a0a28010420c204004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_19 ok_Table2_c43_20

private def t_Table2_c43_22 : NatCert :=
  .branch 54 t_Table2_c43_18 t_Table2_c43_21

private theorem ok_Table2_c43_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31842608ce48b1a29414520c605004920 10 t_Table2_c43_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31842608ce48b1a284000208605004920)
    (m2 := 0x31842608ca08b0a284000208600000820)
    (m3 := 0x30842608ca08b0a284000208600000820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_18 ok_Table2_c43_21

private def t_Table2_c43_23 : NatCert :=
  .branch 68 t_Table2_c43_17 t_Table2_c43_22

private theorem ok_Table2_c43_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31842608ce48b1a39414520c605004920 10 t_Table2_c43_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31842608ce48a1a00004120c605004920)
    (m2 := 0x318422088e08a1a000041208601004920)
    (m3 := 0x218422088e08a1a000041208601004820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_17 ok_Table2_c43_22

private def t_Table2_c43_24 : NatCert :=
  .branch 122 t_Table2_c43_16 t_Table2_c43_23

private theorem ok_Table2_c43_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c42608ce48b1a39414520c605004920 10 t_Table2_c43_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x20002208ce48b1a39414520c605004920)
    (m2 := 0x20002208ca48a0a39414520c605004920)
    (m3 := 0x20002208ca48a0a38004120c205004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_16 ok_Table2_c43_23

private def t_Table2_c43_25 : NatCert :=
  .branch 74 t_Table2_c43_15 t_Table2_c43_24

private theorem ok_Table2_c43_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c42608ce48b1e39414520c605004920 10 t_Table2_c43_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c42608ce08a0028004520c605004920)
    (m2 := 0x31c42208ce08a00280045208205004920)
    (m3 := 0x31c42208ce08a00280045208205000820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_15 ok_Table2_c43_24

private def t_Table2_c43_26 : NatCert :=
  .branch 114 t_Table2_c43_14 t_Table2_c43_25

private theorem ok_Table2_c43_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c46608ce48b1e39414520c605004920 10 t_Table2_c43_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30c002088e48b1e39414520c605004920)
    (m2 := 0x30c002088e48b1a29014520c605004920)
    (m3 := 0x30c002088e48b1a29000420c601004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_14 ok_Table2_c43_25

private def t_Table2_c43_27 : NatCert :=
  .branch 57 t_Table2_c43_13 t_Table2_c43_26

private theorem ok_Table2_c43_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c46608ce48b1e39434520c605004920 10 t_Table2_c43_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c46608ce48b14114045004605004920)
    (m2 := 0x31c464004c40b14114045004605004100)
    (m3 := 0x114464004c40b14114045004605004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_13 ok_Table2_c43_26

private def t_Table2_c43_28 : NatCert :=
  .branch 63 t_Table2_c43_12 t_Table2_c43_27

private theorem ok_Table2_c43_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c46608ce48b1e39c34520c605004920 10 t_Table2_c43_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c46608ce4891410014500c605004920)
    (m2 := 0x31c464004c4891410014500c405004120)
    (m3 := 0x114464004c4891410014500c405004100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_12 ok_Table2_c43_27

private def t_Table2_c43_29 : NatCert :=
  .branch 104 t_Table2_c43_11 t_Table2_c43_28

private theorem ok_Table2_c43_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c46618ce48b1e39c34520c605004920 10 t_Table2_c43_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x318422008a48b1e39c34520c605004920)
    (m2 := 0x318422008a48b0a28834520c605004920)
    (m3 := 0x318422008a48b0a288345208201004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_11 ok_Table2_c43_28

private def t_Table2_c43_30 : NatCert :=
  .branch 116 t_Table2_c43_8 t_Table2_c43_29

private theorem ok_Table2_c43_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c56618ce48b1e39c34520c605004920 10 t_Table2_c43_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x218022088e48b1e39c34520c605004920)
    (m2 := 0x218022088a48a0a38c34520c605004920)
    (m3 := 0x218022088a48a0a38c241208205004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_8 ok_Table2_c43_29

private def t_Table2_c43_31 : NatCert :=
  .branch 92 t_Table2_c43_7 t_Table2_c43_30

private theorem ok_Table2_c43_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c56618cf48b1e39c34520c605004920 10 t_Table2_c43_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c562088808a0a39c34520c605004920)
    (m2 := 0x218522088808a0a38824120c605004920)
    (m3 := 0x218522088808a0a38824120c201000920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_7 ok_Table2_c43_30

private def t_Table2_c43_32 : NatCert :=
  .branch 86 t_Table2_c43_6 t_Table2_c43_31

private theorem ok_Table2_c43_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c56618cf4cb1e39c34520c605004920 10 t_Table2_c43_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c566088e00a0a29c34520c605004920)
    (m2 := 0x218426088e00a0a28c24120c205004920)
    (m3 := 0x218426088e00a0a28c24120c201000820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_6 ok_Table2_c43_31

private def t_Table2_c43_33 : NatCert :=
  .branch 84 t_Table2_c43_5 t_Table2_c43_32

private theorem ok_Table2_c43_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31c56618cf4db1e39c34520c605004920 10 t_Table2_c43_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31c56618cb0821a29c34520c605004920)
    (m2 := 0x30c52618cb0821a298204208605004920)
    (m3 := 0x30c52618cb0821a298204208600000920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_5 ok_Table2_c43_32

private def t_Table2_c43_34 : NatCert :=
  .branch 120 t_Table2_c43_2 t_Table2_c43_33

private theorem ok_Table2_c43_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31d56618cf4db1e39c34520c605004920 10 t_Table2_c43_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x30802208cf4db1e39c34520c605004920)
    (m2 := 0x308022088e0ca1a29c34520c605004920)
    (m3 := 0x308022088e0ca1a298300208605004920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_2 ok_Table2_c43_33

private def t_Table2_c43_35 : NatCert :=
  .branch 44 t_Table2_c43_1 t_Table2_c43_34

private theorem ok_Table2_c43_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31d56618cf4db1e39c34530c605004920 10 t_Table2_c43_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31d56618cf4db1e398200008201004920)
    (m2 := 0x31d56618cf08a1a398200008201000820)
    (m3 := 0x31942208cf08a1a398200008201000820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_1 ok_Table2_c43_34

private def t_Table2_c43_36 : NatCert :=
  .branch 32 t_Table2_c43_0 t_Table2_c43_35

private theorem ok_Table2_c43_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31d56618cf4db1e39c34530c705004920 10 t_Table2_c43_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x31d56618cf4db1e39c340208001000920)
    (m2 := 0x31d56618cf4cb1a298300208001000920)
    (m3 := 0x31c522088e0cb1a298300208001000920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c43_0 ok_Table2_c43_35

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_43`. -/
theorem Table2_132_chunk_43 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x31d56618cf4db1e39c34530c705004920 10 c = true :=
  ⟨t_Table2_c43_36, ok_Table2_c43_36⟩

end ForbiddenDifferences
