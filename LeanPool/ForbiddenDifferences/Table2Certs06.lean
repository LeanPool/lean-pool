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
# Branch-and-Bound Certificates for Table2 (Part 6)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c19_0 : NatCert :=
  (.leaf [0x3f230229475d53045f3b110365496703636202224c4003381a0e03])

private theorem ok_Table2_c19_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaca00812818900020c04024000 7 t_Table2_c19_0 = true := by
  decide

private def t_Table2_c19_1 : NatCert :=
  (.leaf [0x63535903653b4729045f112303302c02493f670326440254361803])

private theorem ok_Table2_c19_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8821802908841124801020000 7 t_Table2_c19_1 = true := by
  decide

private def t_Table2_c19_2 : NatCert :=
  (.leaf [0x650123475d29043b595f11043f496703636202224c4003143202])

private theorem ok_Table2_c19_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaca20012818804020c00120000 7 t_Table2_c19_2 = true := by
  decide

private def t_Table2_c19_3 : NatCert :=
  (.leaf [0x635d5953046547293b045f2311033f4967035e624c03404402181402])

private theorem ok_Table2_c19_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace20812918800020801120000 7 t_Table2_c19_3 = true := by
  decide

private def t_Table2_c19_4 : NatCert :=
  (.leaf [0x5301654723290463593b11045d5f5e03404c4a033f49670322503203])

private theorem ok_Table2_c19_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa8e20916818804020c00020000 7 t_Table2_c19_4 = true := by
  decide

private def t_Table2_c19_5 : NatCert :=
  (.leaf [0x636502535d472904593b5f11043f496703140e02363002624402])

private theorem ok_Table2_c19_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaca20802908841020000124000 7 t_Table2_c19_5 = true := by
  decide

private def t_Table2_c19_6 : NatCert :=
  (.leaf [0x4001500e56033244383e041420263004364c185e044a49022301])

private theorem ok_Table2_c19_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x404116114145004901104000 7 t_Table2_c19_6 = true := by
  decide

private def t_Table2_c19_7 : NatCert :=
  (.leaf [0x5359026547293b045f2311035d3f67033032025e361803146202])

private theorem ok_Table2_c19_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4e20800808845020801120000 7 t_Table2_c19_7 = true := by
  decide

private def t_Table2_c19_8 : NatCert :=
  (.leaf [0x53015d472329045f593b11045e4c1803654967030e560236302603])

private theorem ok_Table2_c19_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0e24812800841024801024000 7 t_Table2_c19_8 = true := by
  decide

private def t_Table2_c19_9 : NatCert :=
  (.leaf [0x14560e380426624450046547293b045f231103404c5e18043f496703, 0x32362030045d535903])

private theorem ok_Table2_c19_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4e24912918945024901124000 8 t_Table2_c19_9 = true := by
  decide

private def t_Table2_c19_10 : NatCert :=
  .branch 62 t_Table2_c19_8 t_Table2_c19_9

private theorem ok_Table2_c19_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4e2491291c945024901124000 8 t_Table2_c19_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4e24812800841024901124000)
    (m2 := 0xa0e24812800841024801024000)
    (m3 := 0xa0e24812800841024801024000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_8 ok_Table2_c19_9

private def t_Table2_c19_11 : NatCert :=
  .branch 74 t_Table2_c19_7 t_Table2_c19_10

private theorem ok_Table2_c19_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4e2491691c945024901124000 8 t_Table2_c19_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4e20800808845024901124000)
    (m2 := 0xa4e20800808845020801124000)
    (m3 := 0xa4e20800808845020801120000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_7 ok_Table2_c19_10

private def t_Table2_c19_12 : NatCert :=
  .branch 99 t_Table2_c19_6 t_Table2_c19_11

private theorem ok_Table2_c19_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace2491691c945024901124000 8 t_Table2_c19_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x40411691c945024901124000)
    (m2 := 0x404116114145024901124000)
    (m3 := 0x404116114145004901104000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_6 ok_Table2_c19_11

private def t_Table2_c19_13 : NatCert :=
  .branch 34 t_Table2_c19_5 t_Table2_c19_12

private theorem ok_Table2_c19_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace2491691c945024d01124000 8 t_Table2_c19_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xace2491691c941020000124000)
    (m2 := 0xace20802908841020000124000)
    (m3 := 0xaca20802908841020000124000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_5 ok_Table2_c19_12

private def t_Table2_c19_14 : NatCert :=
  .branch 26 t_Table2_c19_4 t_Table2_c19_13

private theorem ok_Table2_c19_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace2491691c945024d05124000 8 t_Table2_c19_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xace2491691c945020c00020000)
    (m2 := 0xace24916818804020c00020000)
    (m3 := 0xa8e20916818804020c00020000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_4 ok_Table2_c19_13

private def t_Table2_c19_15 : NatCert :=
  .branch 44 t_Table2_c19_3 t_Table2_c19_14

private theorem ok_Table2_c19_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace2491691c945124d05124000 8 t_Table2_c19_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xace24916918800020801124000)
    (m2 := 0xace20812918800020801120000)
    (m3 := 0xace20812918800020801120000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_3 ok_Table2_c19_14

private def t_Table2_c19_16 : NatCert :=
  .branch 84 t_Table2_c19_2 t_Table2_c19_15

private theorem ok_Table2_c19_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xace2591691c945124d05124000 8 t_Table2_c19_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaca2001281c945124d05124000)
    (m2 := 0xaca20012818804020c05124000)
    (m3 := 0xaca20012818804020c00120000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_2 ok_Table2_c19_15

private def t_Table2_c19_17 : NatCert :=
  .branch 92 t_Table2_c19_1 t_Table2_c19_16

private theorem ok_Table2_c19_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacf2591691c945124d05124000 8 t_Table2_c19_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa882180291c945124d05124000)
    (m2 := 0xa8821802908841124d05124000)
    (m3 := 0xa8821802908841124801020000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_1 ok_Table2_c19_16

private def t_Table2_c19_18 : NatCert :=
  .branch 90 t_Table2_c19_0 t_Table2_c19_17

private theorem ok_Table2_c19_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacf6591691c945124d05124000 8 t_Table2_c19_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaca0081291c945124d05124000)
    (m2 := 0xaca00812818900020d05124000)
    (m3 := 0xaca00812818900020c04024000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c19_0 ok_Table2_c19_17

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_19`. -/
theorem Table2_104_chunk_19 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacf6591691c945124d05124000 8 c = true :=
  ⟨t_Table2_c19_18, ok_Table2_c19_18⟩

private def t_Table2_c20_0 : NatCert :=
  (.leaf [0x1f015f01650d53470413590703253761270426203003365e1803])

private theorem ok_Table2_c20_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c208008000c100e181082080 7 t_Table2_c20_0 = true := by
  decide

private def t_Table2_c20_1 : NatCert :=
  (.leaf [0x2301295d0b05046327610311133b03263002365e1803203e02])

private theorem ok_Table2_c20_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa60000000484102c9010a0820 7 t_Table2_c20_1 = true := by
  decide

private def t_Table2_c20_2 : NatCert :=
  (.leaf [0x65595f031f3b0d130447535d050407670230015e361803203e02])

private theorem ok_Table2_c20_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0e208008048410001810820a0 7 t_Table2_c20_2 = true := by
  decide

private def t_Table2_c20_3 : NatCert :=
  (.leaf [0x3d2d33670415050b1b041f4729130403454b03263002203e02361802])

private theorem ok_Table2_c20_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80000008a06049224189280828 7 t_Table2_c20_3 = true := by
  decide

private def t_Table2_c20_4 : NatCert :=
  (.leaf [0x335d15032507020b111b4504034b2d03302602203e02365e1803])

private theorem ok_Table2_c20_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x600008204049206109220888 7 t_Table2_c20_4 = true := by
  decide

private def t_Table2_c20_5 : NatCert :=
  (.leaf [0x055d4b03110b4563044f0702332d3703302602365e18033e01])

private theorem ok_Table2_c20_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x86000882040c92040010208a0 7 t_Table2_c20_5 = true := by
  decide

private def t_Table2_c20_6 : NatCert :=
  (.leaf [0x37330226300261254f035d2947033d670303365e1803203e02])

private theorem ok_Table2_c20_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x826000808060c9026101000008 7 t_Table2_c20_6 = true := by
  decide

private def t_Table2_c20_7 : NatCert :=
  (.leaf [0x0533021b45022d674b035d0b635304302602365e1803203e02])

private theorem ok_Table2_c20_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x88600808204049204109000820 7 t_Table2_c20_7 = true := by
  decide

private def t_Table2_c20_8 : NatCert :=
  (.leaf [0x25013b0d0703373d032d044f4502263002203e02361802])

private theorem ok_Table2_c20_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x802068c1206101002088 7 t_Table2_c20_8 = true := by
  decide

private def t_Table2_c20_9 : NatCert :=
  (.leaf [0x050129250223070d030b1b6303454b0230262003365e1803])

private theorem ok_Table2_c20_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84000082000410269090028a0 7 t_Table2_c20_9 = true := by
  decide

private def t_Table2_c20_10 : NatCert :=
  (.leaf [0x4b01470b45630405332d03030d023001365e1803203e02])

private theorem ok_Table2_c20_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8400008a04049200101002828 7 t_Table2_c20_10 = true := by
  decide

private def t_Table2_c20_11 : NatCert :=
  (.leaf [0x332d61034f151b0367030703302602365e1803203e02])

private theorem ok_Table2_c20_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x82400080004049204109200088 7 t_Table2_c20_11 = true := by
  decide

private def t_Table2_c20_12 : NatCert :=
  (.leaf [0x332d02230507034f4b020d3702302602365e1803203e02])

private theorem ok_Table2_c20_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000880040c92049010020a0 7 t_Table2_c20_12 = true := by
  decide

private def t_Table2_c20_13 : NatCert :=
  (.leaf [0x370d024f45023026023b5902365e1803616702203e02])

private theorem ok_Table2_c20_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824200802048c1004101002000 7 t_Table2_c20_13 = true := by
  decide

private def t_Table2_c20_14 : NatCert :=
  (.leaf [0x0d073b03302602034b02595302365e1803203e021b01])

private theorem ok_Table2_c20_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x420808004841004109002088 7 t_Table2_c20_14 = true := by
  decide

private def t_Table2_c20_15 : NatCert :=
  (.leaf [0x4f451b6104590b530315036703373b02302602365e1803203e02])

private theorem ok_Table2_c20_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824208802048c1004109200808 7 t_Table2_c20_15 = true := by
  decide

private def t_Table2_c20_16 : NatCert :=
  (.leaf [0x4f454b61040d0b532904036715033b075903302602365e1803203e02, 0x2d1b3703])

private theorem ok_Table2_c20_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824208882048c1224109202888 8 t_Table2_c20_16 = true := by
  decide

private def t_Table2_c20_17 : NatCert :=
  .branch 35 t_Table2_c20_15 t_Table2_c20_16

private theorem ok_Table2_c20_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824208882048c1224909202888 8 t_Table2_c20_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x824208882048c1004109202888)
    (m2 := 0x824208802048c1004109200808)
    (m3 := 0x824208802048c1004109200808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_15 ok_Table2_c20_16

private def t_Table2_c20_18 : NatCert :=
  .branch 51 t_Table2_c20_14 t_Table2_c20_17

private theorem ok_Table2_c20_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824208882048c9224909202888 8 t_Table2_c20_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x82420888004841004109202888)
    (m2 := 0x420808004841004109002088)
    (m3 := 0x420808004841004109002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_14 ok_Table2_c20_17

private def t_Table2_c20_19 : NatCert :=
  .branch 5 t_Table2_c20_13 t_Table2_c20_18

private theorem ok_Table2_c20_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x824208882048c92249092028a8 8 t_Table2_c20_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x824208882048c9224909002000)
    (m2 := 0x824208882048c1004101002000)
    (m3 := 0x824200802048c1004101002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_13 ok_Table2_c20_18

private def t_Table2_c20_20 : NatCert :=
  .branch 99 t_Table2_c20_12 t_Table2_c20_19

private theorem ok_Table2_c20_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a4208882048c92249092028a8 8 t_Table2_c20_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4000882048c92249092028a8)
    (m2 := 0x4000880040c92249092028a8)
    (m3 := 0x4000880040c92049010020a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_12 ok_Table2_c20_19

private def t_Table2_c20_21 : NatCert :=
  .branch 71 t_Table2_c20_11 t_Table2_c20_20

private theorem ok_Table2_c20_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420888a048c92249092028a8 8 t_Table2_c20_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a4000800040492249092028a8)
    (m2 := 0x824000800040492041092028a8)
    (m3 := 0x82400080004049204109200088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_11 ok_Table2_c20_20

private def t_Table2_c20_22 : NatCert :=
  .branch 37 t_Table2_c20_10 t_Table2_c20_21

private theorem ok_Table2_c20_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420888a048c92269092028a8 8 t_Table2_c20_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a420888a048492001010028a8)
    (m2 := 0x8a400008a04049200101002828)
    (m3 := 0x8400008a04049200101002828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_10 ok_Table2_c20_21

private def t_Table2_c20_23 : NatCert :=
  .branch 61 t_Table2_c20_9 t_Table2_c20_22

private theorem ok_Table2_c20_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a420888a068c92269092028a8 8 t_Table2_c20_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a4208082000410269092028a8)
    (m2 := 0x84000082000410269090028a8)
    (m3 := 0x84000082000410269090028a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_9 ok_Table2_c20_22

private def t_Table2_c20_24 : NatCert :=
  .branch 93 t_Table2_c20_8 t_Table2_c20_23

private theorem ok_Table2_c20_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a620888a068c92269092028a8 8 t_Table2_c20_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80a068c92269092028a8)
    (m2 := 0x802068c12069092028a8)
    (m3 := 0x802068c1206101002088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_8 ok_Table2_c20_23

private def t_Table2_c20_25 : NatCert :=
  .branch 19 t_Table2_c20_7 t_Table2_c20_24

private theorem ok_Table2_c20_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a620888a068c92269092828a8 8 t_Table2_c20_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a620888a068c9224109000820)
    (m2 := 0x8a620888204049204109000820)
    (m3 := 0x88600808204049204109000820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_7 ok_Table2_c20_24

private def t_Table2_c20_26 : NatCert :=
  .branch 17 t_Table2_c20_6 t_Table2_c20_25

private theorem ok_Table2_c20_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a620888a068c92269092a28a8 8 t_Table2_c20_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a620888a068c9226101000008)
    (m2 := 0x8a6208888060c9026101000008)
    (m3 := 0x826000808060c9026101000008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_6 ok_Table2_c20_25

private def t_Table2_c20_27 : NatCert :=
  .branch 31 t_Table2_c20_5 t_Table2_c20_26

private theorem ok_Table2_c20_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8a620888a068c92269892a28a8 8 t_Table2_c20_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a620888a068c92040010208a8)
    (m2 := 0x8a6200882040c92040010208a0)
    (m3 := 0x86000882040c92040010208a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_5 ok_Table2_c20_26

private def t_Table2_c20_28 : NatCert :=
  .branch 101 t_Table2_c20_4 t_Table2_c20_27

private theorem ok_Table2_c20_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaa620888a068c92269892a28a8 8 t_Table2_c20_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x600088a068c92269892a28a8)
    (m2 := 0x6000082040492269892a28a8)
    (m3 := 0x6000082040492061092208a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_4 ok_Table2_c20_27

private def t_Table2_c20_29 : NatCert :=
  .branch 95 t_Table2_c20_3 t_Table2_c20_28

private theorem ok_Table2_c20_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaae20888a068c92269892a28a8 8 t_Table2_c20_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80000008a068c92269892a28a8)
    (m2 := 0x80000008a060492269892a28a8)
    (m3 := 0x80000008a06049224189280828) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_3 ok_Table2_c20_28

private def t_Table2_c20_30 : NatCert :=
  .branch 39 t_Table2_c20_2 t_Table2_c20_29

private theorem ok_Table2_c20_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaae20888a068c922e9892a28a8 8 t_Table2_c20_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaae20888a068410001810a28a8)
    (m2 := 0xaae208008048410001810820a0)
    (m3 := 0xa0e208008048410001810820a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_2 ok_Table2_c20_29

private def t_Table2_c20_31 : NatCert :=
  .branch 73 t_Table2_c20_1 t_Table2_c20_30

private theorem ok_Table2_c20_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaae2088aa068c922e9892a28a8 8 t_Table2_c20_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaae0000000484922e9892a28a8)
    (m2 := 0xa60000000484102c9010a28a8)
    (m3 := 0xa60000000484102c9010a0820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_1 ok_Table2_c20_30

private def t_Table2_c20_32 : NatCert :=
  .branch 63 t_Table2_c20_0 t_Table2_c20_31

private theorem ok_Table2_c20_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaae2088aa0e8c922e9892a28a8 8 t_Table2_c20_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xaae208008000c102e9892a28a8)
    (m2 := 0x22c208008000c100e1810820a8)
    (m3 := 0x22c208008000c100e181082080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c20_0 ok_Table2_c20_31

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_20`. -/
theorem Table2_104_chunk_20 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaae2088aa0e8c922e9892a28a8 8 c = true :=
  ⟨t_Table2_c20_32, ok_Table2_c20_32⟩

private def t_Table2_c21_0 : NatCert :=
  (.leaf [0x23015d29050b045711633b045e4c02136102180e025c403e03])

private theorem ok_Table2_c21_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa7080100148000208010a4820 7 t_Table2_c21_0 = true := by
  decide

private def t_Table2_c21_1 : NatCert :=
  (.leaf [0x27230211050b032957633b04302c0213610208361803544402])

private theorem ok_Table2_c21_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0090001008411288010a0920 7 t_Table2_c21_1 = true := by
  decide

private def t_Table2_c21_2 : NatCert :=
  (.leaf [0x5d230503290b27031163573b041361024c405e18045008023801])

private theorem ok_Table2_c21_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6081100109000288010a0920 7 t_Table2_c21_2 = true := by
  decide

private def t_Table2_c21_3 : NatCert :=
  (.leaf [0x295d0b05042761026311573b04131402232202623e504404])

private theorem ok_Table2_c21_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe208100104800028c001a0820 7 t_Table2_c21_3 = true := by
  decide

private def t_Table2_c21_4 : NatCert :=
  (.leaf [0x232702295d0b05046311573b0413610230015e18021a3802])

private theorem ok_Table2_c21_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6080000009010288050a0820 7 t_Table2_c21_4 = true := by
  decide

private def t_Table2_c21_5 : NatCert :=
  (.leaf [0x232702295d0b05046357113b041361025e22184c043014020e2c02])

private theorem ok_Table2_c21_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa608010000801128c011a4820 7 t_Table2_c21_5 = true := by
  decide

private def t_Table2_c21_6 : NatCert :=
  (.leaf [0x5d570523041a54180e04225e404c0429270b036362610311133b03, 0x1432383e042c30085a04])

private theorem ok_Table2_c21_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649010014905128c051a4920 8 t_Table2_c21_6 = true := by
  decide

private def t_Table2_c21_7 : NatCert :=
  .branch 68 t_Table2_c21_5 t_Table2_c21_6

private theorem ok_Table2_c21_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649010114905128c051a4920 8 t_Table2_c21_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe648010000801128c051a4920)
    (m2 := 0xa608010000801128c011a4920)
    (m3 := 0xa608010000801128c011a4820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_5 ok_Table2_c21_6

private def t_Table2_c21_8 : NatCert :=
  .branch 80 t_Table2_c21_4 t_Table2_c21_7

private theorem ok_Table2_c21_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649110114905128c051a4920 8 t_Table2_c21_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa608000000905128c051a4920)
    (m2 := 0xa6080000009010288051a4920)
    (m3 := 0xa6080000009010288050a0820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_4 ok_Table2_c21_7

private def t_Table2_c21_9 : NatCert :=
  .branch 54 t_Table2_c21_3 t_Table2_c21_8

private theorem ok_Table2_c21_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649110114945128c051a4920 8 t_Table2_c21_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe649110104800028c051a4920)
    (m2 := 0xe208100104800028c001a0820)
    (m3 := 0xe208100104800028c001a0820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_3 ok_Table2_c21_8

private def t_Table2_c21_10 : NatCert :=
  .branch 32 t_Table2_c21_2 t_Table2_c21_9

private theorem ok_Table2_c21_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe649110114945128d051a4920 8 t_Table2_c21_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe6491101149400288010a0920)
    (m2 := 0xe6481100109000288010a0920)
    (m3 := 0xa6081100109000288010a0920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_2 ok_Table2_c21_9

private def t_Table2_c21_11 : NatCert :=
  .branch 92 t_Table2_c21_1 t_Table2_c21_10

private theorem ok_Table2_c21_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe749110114945128d051a4920 8 t_Table2_c21_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa009000114945128d051a4920)
    (m2 := 0xa009000100841128d051a4920)
    (m3 := 0xa0090001008411288010a0920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_1 ok_Table2_c21_10

private def t_Table2_c21_12 : NatCert :=
  .branch 38 t_Table2_c21_0 t_Table2_c21_11

private theorem ok_Table2_c21_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74911011494512cd051a4920 8 t_Table2_c21_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xe7491101148000208010a4920)
    (m2 := 0xe7080100148000208010a4820)
    (m3 := 0xa7080100148000208010a4820) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c21_0 ok_Table2_c21_11

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_21`. -/
theorem Table2_104_chunk_21 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xe74911011494512cd051a4920 8 c = true :=
  ⟨t_Table2_c21_12, ok_Table2_c21_12⟩

private def t_Table2_c22_0 : NatCert :=
  (.leaf [0x131107030d3b651f044f45023d03372d044c01180e02403e02])

private theorem ok_Table2_c22_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x200000902168802000810a6088 7 t_Table2_c22_0 = true := by
  decide

private def t_Table2_c22_1 : NatCert :=
  (.leaf [0x0d1f6503133b250704033d2d0311274503203002373802361a1803])

private theorem ok_Table2_c22_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x200000002029c120a1850a2088 7 t_Table2_c22_1 = true := by
  decide

private def t_Table2_c22_2 : NatCert :=
  (.leaf [0x0d033703134f0725043b3d1f650427451103181402444002624c02])

private theorem ok_Table2_c22_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2400009031288000a0811a2088 7 t_Table2_c22_2 = true := by
  decide

private def t_Table2_c22_3 : NatCert :=
  (.leaf [0x370d03033d3b651f041325074f0427112d03360e02143002184c2203])

private theorem ok_Table2_c22_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x200000900028c120a4811a6088 7 t_Table2_c22_3 = true := by
  decide

private def t_Table2_c22_4 : NatCert :=
  (.leaf [0x3d0302130725033b0d1f65044f450211272d03224a023e146203])

private theorem ok_Table2_c22_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2400008420680020a4801a2088 7 t_Table2_c22_4 = true := by
  decide

private def t_Table2_c22_5 : NatCert :=
  (.leaf [0x3b0d6503134f2503033d2d0327114503070802184c4003373802])

private theorem ok_Table2_c22_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2000009021298020a0010a2188 7 t_Table2_c22_5 = true := by
  decide

private def t_Table2_c22_6 : NatCert :=
  (.leaf [0x3b0d1f6504134f0725044c4a2240043e143862042711450337033d2d04, 0x0e181a5404305a083204])

private theorem ok_Table2_c22_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2404109421698520a4851a6188 8 t_Table2_c22_6 = true := by
  decide

private def t_Table2_c22_7 : NatCert :=
  .branch 32 t_Table2_c22_5 t_Table2_c22_6

private theorem ok_Table2_c22_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2404109421698520a5851a6188 8 t_Table2_c22_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2404109421698020a0010a2188)
    (m2 := 0x2404009021298020a0010a2188)
    (m3 := 0x2000009021298020a0010a2188) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_5 ok_Table2_c22_6

private def t_Table2_c22_8 : NatCert :=
  .branch 54 t_Table2_c22_4 t_Table2_c22_7

private theorem ok_Table2_c22_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240410942169c520a5851a6188 8 t_Table2_c22_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2404109420680020a5851a6188)
    (m2 := 0x2400008420680020a4801a2088)
    (m3 := 0x2400008420680020a4801a2088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_4 ok_Table2_c22_7

private def t_Table2_c22_9 : NatCert :=
  .branch 68 t_Table2_c22_3 t_Table2_c22_8

private theorem ok_Table2_c22_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240410943169c520a5851a6188 8 t_Table2_c22_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x240400900028c120a5851a6188)
    (m2 := 0x200000900028c120a4811a6188)
    (m3 := 0x200000900028c120a4811a6088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_3 ok_Table2_c22_8

private def t_Table2_c22_10 : NatCert :=
  .branch 44 t_Table2_c22_2 t_Table2_c22_9

private theorem ok_Table2_c22_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240410943169c530a5851a6188 8 t_Table2_c22_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x2404109431288000a0811a6188)
    (m2 := 0x2400009031288000a0811a2088)
    (m3 := 0x2400009031288000a0811a2088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_2 ok_Table2_c22_9

private def t_Table2_c22_11 : NatCert :=
  .branch 80 t_Table2_c22_1 t_Table2_c22_10

private theorem ok_Table2_c22_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240411943169c530a5851a6188 8 t_Table2_c22_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x200000002029c530a5851a6188)
    (m2 := 0x200000002029c120a1851a6188)
    (m3 := 0x200000002029c120a1850a2088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_1 ok_Table2_c22_10

private def t_Table2_c22_12 : NatCert :=
  .branch 38 t_Table2_c22_0 t_Table2_c22_11

private theorem ok_Table2_c22_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240411943169c530e5851a6188 8 t_Table2_c22_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x240411943168802000810a6188)
    (m2 := 0x240000902168802000810a6088)
    (m3 := 0x200000902168802000810a6088) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c22_0 ok_Table2_c22_11

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_22`. -/
theorem Table2_104_chunk_22 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x240411943169c530e5851a6188 8 c = true :=
  ⟨t_Table2_c22_12, ok_Table2_c22_12⟩

private def t_Table2_c23_0 : NatCert :=
  (.leaf [0x655337030d47131f04615702595f07035e184c035c0e02])

private theorem ok_Table2_c23_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22d28810800080000081086080 7 t_Table2_c23_0 = true := by
  decide

private def t_Table2_c23_1 : NatCert :=
  (.leaf [0x13651f0353475703595f070361253727045a30026244025e4c2203])

private theorem ok_Table2_c23_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26c6881090008100a480080080 7 t_Table2_c23_1 = true := by
  decide

private def t_Table2_c23_2 : NatCert :=
  (.leaf [0x5f6502130d07035953475704185e4c0325612703085002373802])

private theorem ok_Table2_c23_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c2891080018000a001082180 7 t_Table2_c23_2 = true := by
  decide

private def t_Table2_c23_3 : NatCert :=
  (.leaf [0x13651f030d5f0703376125270453475703224c0262381a03])

private theorem ok_Table2_c23_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2680881080018000a484082080 7 t_Table2_c23_3 = true := by
  decide

private def t_Table2_c23_4 : NatCert :=
  (.leaf [0x13651f035f0d0703595347570430015e4c180308500225612703])

private theorem ok_Table2_c23_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c2891080000100a081082180 7 t_Table2_c23_4 = true := by
  decide

private def t_Table2_c23_5 : NatCert :=
  (.leaf [0x13651f035f0d0703620161372527045c224c031432080359475703])

private theorem ok_Table2_c23_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2692801080008400a480182180 7 t_Table2_c23_5 = true := by
  decide

private def t_Table2_c23_6 : NatCert :=
  (.leaf [0x36322c30044c225e180408504a44045f0d070359534757043725612704, 0x141a5c620413651f03])

private theorem ok_Table2_c23_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d289149000c510a485182180 8 t_Table2_c23_6 = true := by
  decide

private def t_Table2_c23_7 : NatCert :=
  .branch 84 t_Table2_c23_5 t_Table2_c23_6

private theorem ok_Table2_c23_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d299149000c510a485182180 8 t_Table2_c23_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x269280108000c510a485182180)
    (m2 := 0x2692801080008400a485182180)
    (m3 := 0x2692801080008400a480182180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_5 ok_Table2_c23_6

private def t_Table2_c23_8 : NatCert :=
  .branch 56 t_Table2_c23_4 t_Table2_c23_7

private theorem ok_Table2_c23_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d299149001c510a485182180 8 t_Table2_c23_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d2991080000100a485182180)
    (m2 := 0x22c2891080000100a081082180)
    (m3 := 0x22c2891080000100a081082180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_4 ok_Table2_c23_7

private def t_Table2_c23_9 : NatCert :=
  .branch 90 t_Table2_c23_3 t_Table2_c23_8

private theorem ok_Table2_c23_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d699149001c510a485182180 8 t_Table2_c23_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x268088109001c510a485182180)
    (m2 := 0x2680881080018000a485182180)
    (m3 := 0x2680881080018000a484082080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_3 ok_Table2_c23_8

private def t_Table2_c23_10 : NatCert :=
  .branch 32 t_Table2_c23_2 t_Table2_c23_9

private theorem ok_Table2_c23_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d699149001c510a585182180 8 t_Table2_c23_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d699149001c000a001082180)
    (m2 := 0x26d6891080018000a001082180)
    (m3 := 0x22c2891080018000a001082180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_2 ok_Table2_c23_9

private def t_Table2_c23_11 : NatCert :=
  .branch 14 t_Table2_c23_1 t_Table2_c23_10

private theorem ok_Table2_c23_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d699149001c510a585186180 8 t_Table2_c23_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d699149001c510a480080080)
    (m2 := 0x26d6991490008100a480080080)
    (m3 := 0x26c6881090008100a480080080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_1 ok_Table2_c23_10

private def t_Table2_c23_12 : NatCert :=
  .branch 38 t_Table2_c23_0 t_Table2_c23_11

private theorem ok_Table2_c23_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d699149001c510e585186180 8 t_Table2_c23_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d69914900080000081086180)
    (m2 := 0x26d28810800080000081086080)
    (m3 := 0x22d28810800080000081086080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c23_0 ok_Table2_c23_11

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_23`. -/
theorem Table2_104_chunk_23 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d699149001c510e585186180 8 c = true :=
  ⟨t_Table2_c23_12, ok_Table2_c23_12⟩

private def t_Table2_c24_0 : NatCert :=
  (.leaf [0x595f02073b0d130465475305044c185e40040850025767023801])

private theorem ok_Table2_c24_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c289108109000000010821a0 7 t_Table2_c24_0 = true := by
  decide

private def t_Table2_c24_1 : NatCert :=
  (.leaf [0x473b1f1304650d535f040705025767026201380e1a034c224003])

private theorem ok_Table2_c24_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa48088108109000004840860a0 7 t_Table2_c24_1 = true := by
  decide

private def t_Table2_c24_2 : NatCert :=
  (.leaf [0x1359023b070d5f04651f6703475705032240025c4c620314320803])

private theorem ok_Table2_c24_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa49280108108040004801821a0 7 t_Table2_c24_2 = true := by
  decide

private def t_Table2_c24_3 : NatCert :=
  (.leaf [0x505c32033e4a222c04381a62440408140e180436404c30045e5f02076702])

private theorem ok_Table2_c24_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84d00114114145100405104180 7 t_Table2_c24_3 = true := by
  decide

private def t_Table2_c24_4 : NatCert :=
  (.leaf [0x59131f033b0d075f046553050357670218015e3002361a3803])

private theorem ok_Table2_c24_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c288000009410000850820a0 7 t_Table2_c24_4 = true := by
  decide

private def t_Table2_c24_5 : NatCert :=
  (.leaf [0x595f02073b0d1304651f670353570503302c02361802084402])

private theorem ok_Table2_c24_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa08288001008411000810821a0 7 t_Table2_c24_5 = true := by
  decide

private def t_Table2_c24_6 : NatCert :=
  (.leaf [0x595f02073b0d1304651f6703535705035e40304c04180802])

private theorem ok_Table2_c24_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c288100108010000810821a0 7 t_Table2_c24_6 = true := by
  decide

private def t_Table2_c24_7 : NatCert :=
  (.leaf [0x650d02131f593b042c3202080e141a043e4a440307670253570503])

private theorem ok_Table2_c24_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa00288041048041000841861a0 7 t_Table2_c24_7 = true := by
  decide

private def t_Table2_c24_8 : NatCert :=
  (.leaf [0x404c224a04591f13033b0d075f041a3e44620465530503576702, 0x08140e1804362c323004])

private theorem ok_Table2_c24_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa48288141148451004851861a0 8 t_Table2_c24_8 = true := by
  decide

private def t_Table2_c24_9 : NatCert :=
  .branch 94 t_Table2_c24_7 t_Table2_c24_8

private theorem ok_Table2_c24_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c288141148451004851861a0 8 t_Table2_c24_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa00288041148451004851861a0)
    (m2 := 0xa00288041048041004851861a0)
    (m3 := 0xa00288041048041000841861a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_7 ok_Table2_c24_8

private def t_Table2_c24_10 : NatCert :=
  .branch 56 t_Table2_c24_6 t_Table2_c24_9

private theorem ok_Table2_c24_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c288141149451004851861a0 8 t_Table2_c24_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4c288100108010004851861a0)
    (m2 := 0xa0c288100108010000810821a0)
    (m3 := 0xa0c288100108010000810821a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_6 ok_Table2_c24_9

private def t_Table2_c24_11 : NatCert :=
  .branch 92 t_Table2_c24_5 t_Table2_c24_10

private theorem ok_Table2_c24_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d288141149451004851861a0 8 t_Table2_c24_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa08288001149451004851861a0)
    (m2 := 0xa08288001008411004851861a0)
    (m3 := 0xa08288001008411000810821a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_5 ok_Table2_c24_10

private def t_Table2_c24_12 : NatCert :=
  .branch 80 t_Table2_c24_4 t_Table2_c24_11

private theorem ok_Table2_c24_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d289141149451004851861a0 8 t_Table2_c24_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa0c288000009451004851861a0)
    (m2 := 0xa0c288000009410000851861a0)
    (m3 := 0xa0c288000009410000850820a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_4 ok_Table2_c24_11

private def t_Table2_c24_13 : NatCert :=
  .branch 71 t_Table2_c24_3 t_Table2_c24_12

private theorem ok_Table2_c24_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d289149149451004851861a0 8 t_Table2_c24_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d001141141451004851861a0)
    (m2 := 0x84d001141141451004051061a0)
    (m3 := 0x84d00114114145100405104180) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_3 ok_Table2_c24_12

private def t_Table2_c24_14 : NatCert :=
  .branch 84 t_Table2_c24_2 t_Table2_c24_13

private theorem ok_Table2_c24_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d299149149451004851861a0 8 t_Table2_c24_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa49280108149451004851861a0)
    (m2 := 0xa49280108108040004851861a0)
    (m3 := 0xa49280108108040004801821a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_2 ok_Table2_c24_13

private def t_Table2_c24_15 : NatCert :=
  .branch 90 t_Table2_c24_1 t_Table2_c24_14

private theorem ok_Table2_c24_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d699149149451004851861a0 8 t_Table2_c24_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa48088109149451004851861a0)
    (m2 := 0xa48088108109000004851861a0)
    (m3 := 0xa48088108109000004840860a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_1 ok_Table2_c24_14

private def t_Table2_c24_16 : NatCert :=
  .branch 32 t_Table2_c24_0 t_Table2_c24_15

private theorem ok_Table2_c24_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d699149149451005851861a0 8 t_Table2_c24_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4d699149149400000010821a0)
    (m2 := 0xa4d689108109000000010821a0)
    (m3 := 0xa0c289108109000000010821a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c24_0 ok_Table2_c24_15

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_24`. -/
theorem Table2_104_chunk_24 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4d699149149451005851861a0 8 c = true :=
  ⟨t_Table2_c24_16, ok_Table2_c24_16⟩

private def t_Table2_c25_0 : NatCert :=
  (.leaf [0x330502572d4b67041b450b032240025c4c6203635f02320802])

private theorem ok_Table2_c25_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c90801821000c200408000920 7 t_Table2_c25_0 = true := by
  decide

private def t_Table2_c25_1 : NatCert :=
  (.leaf [0x6201670302614f02332d230315051b0b045c224c400432140803])

private theorem ok_Table2_c25_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8610009001000c200c08300928 7 t_Table2_c25_1 = true := by
  decide

private def t_Table2_c25_2 : NatCert :=
  (.leaf [0x334529031b1f1503473d653704572d4b03616362031432025c4c224004])

private theorem ok_Table2_c25_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2e108018a1208c220488300000 7 t_Table2_c25_2 = true := by
  decide

private def t_Table2_c25_3 : NatCert :=
  (.leaf [0x454b02372d022347290d04655f59036162025c224c4004320802])

private theorem ok_Table2_c25_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26920018a10084220c00002100 7 t_Table2_c25_3 = true := by
  decide

private def t_Table2_c25_4 : NatCert :=
  (.leaf [0x23470529040b1159035c224c40040d030232140803])

private theorem ok_Table2_c25_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x120010810004020c00122928 7 t_Table2_c25_4 = true := by
  decide

private def t_Table2_c25_5 : NatCert :=
  (.leaf [0x620163450b03594f021b37023d036703143208035c4c4003])

private theorem ok_Table2_c25_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8c120090212084000008100908 7 t_Table2_c25_5 = true := by
  decide

private def t_Table2_c25_6 : NatCert :=
  (.leaf [0x334f3d03370d021f25022d4b05035c4c22400432140803])

private theorem ok_Table2_c25_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x10009801208c202480102120 7 t_Table2_c25_6 = true := by
  decide

private def t_Table2_c25_7 : NatCert :=
  (.leaf [0x33011b4f250362015f11025c224c40042d67030332140803])

private theorem ok_Table2_c25_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x8490009001000c202408120108 7 t_Table2_c25_7 = true := by
  decide

private def t_Table2_c25_8 : NatCert :=
  (.leaf [0x110d025f5965034b03021f251b0362014c5c224004140802])

private theorem ok_Table2_c25_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24920018010000002488122108 7 t_Table2_c25_8 = true := by
  decide

private def t_Table2_c25_9 : NatCert :=
  (.leaf [0x111b45030b0529034f59020d5f370362015c4c22400432140803])

private theorem ok_Table2_c25_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4920090210084020408122920 7 t_Table2_c25_9 = true := by
  decide

private def t_Table2_c25_10 : NatCert :=
  (.leaf [0x1105574b04594f5f25042d03373d041b450b0362015c4c22400432140803, 0x29650d1f04])

private theorem ok_Table2_c25_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24928098212084222488122928 8 t_Table2_c25_10 = true := by
  decide

private def t_Table2_c25_11 : NatCert :=
  .branch 103 t_Table2_c25_9 t_Table2_c25_10

private theorem ok_Table2_c25_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4928098212084222488122928 8 t_Table2_c25_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4920098212084222488122928)
    (m2 := 0x4920090210084222488122928)
    (m3 := 0x4920090210084020408122928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_9 ok_Table2_c25_10

private def t_Table2_c25_12 : NatCert :=
  .branch 51 t_Table2_c25_8 t_Table2_c25_11

private theorem ok_Table2_c25_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa492809821208c222488122928 8 t_Table2_c25_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4928098010000002488122928)
    (m2 := 0x24920018010000002488122108)
    (m3 := 0x24920018010000002488122108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_8 ok_Table2_c25_11

private def t_Table2_c25_13 : NatCert :=
  .branch 71 t_Table2_c25_7 t_Table2_c25_12

private theorem ok_Table2_c25_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4928098a1208c222488122928 8 t_Table2_c25_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa490009001000c222488122928)
    (m2 := 0x8490009001000c202408122928)
    (m3 := 0x8490009001000c202408120108) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_7 ok_Table2_c25_12

private def t_Table2_c25_14 : NatCert :=
  .branch 99 t_Table2_c25_6 t_Table2_c25_13

private theorem ok_Table2_c25_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xac928098a1208c222488122928 8 t_Table2_c25_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x100098a1208c222488122928)
    (m2 := 0x10009801208c222488122928)
    (m3 := 0x10009801208c202480102128) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_6 ok_Table2_c25_13

private def t_Table2_c25_15 : NatCert :=
  .branch 35 t_Table2_c25_5 t_Table2_c25_14

private theorem ok_Table2_c25_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xac928098a1208c222c88122928 8 t_Table2_c25_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xac928098a12084000008102928)
    (m2 := 0xac920090212084000008100908)
    (m3 := 0x8c120090212084000008100908) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_5 ok_Table2_c25_14

private def t_Table2_c25_16 : NatCert :=
  .branch 97 t_Table2_c25_4 t_Table2_c25_15

private theorem ok_Table2_c25_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1208c222c88122928 8 t_Table2_c25_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x120018a1208c222c88122928)
    (m2 := 0x120010810004022c88122928)
    (m3 := 0x120010810004020c00122928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_4 ok_Table2_c25_15

private def t_Table2_c25_17 : NatCert :=
  .branch 21 t_Table2_c25_3 t_Table2_c25_16

private theorem ok_Table2_c25_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1208c222c88322928 8 t_Table2_c25_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xae928098a1208c220c00002100)
    (m2 := 0xae928098a10084220c00002100)
    (m3 := 0x26920018a10084220c00002100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_3 ok_Table2_c25_16

private def t_Table2_c25_18 : NatCert :=
  .branch 7 t_Table2_c25_2 t_Table2_c25_17

private theorem ok_Table2_c25_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1208c222c883229a8 8 t_Table2_c25_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xae928098a1208c222c88300000)
    (m2 := 0xae928098a1208c220488300000)
    (m3 := 0xae108018a1208c220488300000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_2 ok_Table2_c25_17

private def t_Table2_c25_19 : NatCert :=
  .branch 59 t_Table2_c25_1 t_Table2_c25_18

private theorem ok_Table2_c25_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1288c222c883229a8 8 t_Table2_c25_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xae92809001000c202c883229a8)
    (m2 := 0x8610009001000c200c08300928)
    (m3 := 0x8610009001000c200c08300928) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_1 ok_Table2_c25_18

private def t_Table2_c25_20 : NatCert :=
  .branch 19 t_Table2_c25_0 t_Table2_c25_19

private theorem ok_Table2_c25_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1288c222c883a29a8 8 t_Table2_c25_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xae928098a1288c220408000920)
    (m2 := 0xae92809821000c200408000920)
    (m3 := 0x8c90801821000c200408000920) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c25_0 ok_Table2_c25_19

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_25`. -/
theorem Table2_104_chunk_25 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xae928098a1288c222c883a29a8 8 c = true :=
  ⟨t_Table2_c25_20, ok_Table2_c25_20⟩

end ForbiddenDifferences
