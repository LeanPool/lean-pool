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
# Branch-and-Bound Certificates for Table2 (Part 25)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c60_0 : NatCert :=
  (.leaf [0x2d21025d81632f0467616b43045e18020583024c56025c403e03807c7603, 0x7f7b5103])

private theorem ok_Table2_c60_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840088a704210094000a00201000020 9 t_Table2_c60_0 = true := by
  decide

private def t_Table2_c60_1 : NatCert :=
  (.leaf [0x2d7f517b04056b2f0363812103302c0236547c1804678302084402747602, 0x61432703])

private theorem ok_Table2_c60_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9850088a001200180041b08201000120 9 t_Table2_c60_1 = true := by
  decide

private def t_Table2_c60_2 : NatCert :=
  (.leaf [0x056b2f035d63812104617f2743046783027c3618033076025e6e023e01, 0x2d517b03])

private theorem ok_Table2_c60_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9840488a600200084041a08201000020 9 t_Table2_c60_2 = true := by
  decide

private def t_Table2_c60_3 : NatCert :=
  (.leaf [0x816b7b037f614327047c3618030583021a8038035e6802307602, 0x2d2f025d67632104])

private theorem ok_Table2_c60_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840098a600000080141a08205000020 9 t_Table2_c60_3 = true := by
  decide

private def t_Table2_c60_4 : NatCert :=
  (.leaf [0x815d7b037f6351270422383e03684a746e046761436b040583027c1802, 0x806244032d2102])

private theorem ok_Table2_c60_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9810498e200204184100208601000020 9 t_Table2_c60_4 = true := by
  decide

private def t_Table2_c60_5 : NatCert :=
  (.leaf [0x365a1854045d8121032743022d7f517b04056b2f037c7602678302, 0x4a2240032c083203])

private theorem ok_Table2_c60_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa98400880241204090044b08601000120 9 t_Table2_c60_5 = true := by
  decide

private def t_Table2_c60_6 : NatCert :=
  (.leaf [0x2d6761430463272103816b2f031a0118367c03545a443e04058302, 0x7f015d517b03])

private theorem ok_Table2_c60_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9800088a241200184040a08205000020 9 t_Table2_c60_6 = true := by
  decide

private def t_Table2_c60_7 : NatCert :=
  (.leaf [0x5d636721047f612743047c5e02816b2f03058302404402804c7603181402, 0x517b02])

private theorem ok_Table2_c60_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840088a600210190000808201100020 9 t_Table2_c60_7 = true := by
  decide

private def t_Table2_c60_8 : NatCert :=
  (.leaf [0x2d7b02816b2f03517f6127042122020583025e4c36037c7602181402, 0x5d636703])

private theorem ok_Table2_c60_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa9840088a600210000040a08601100020 9 t_Table2_c60_8 = true := by
  decide

private def t_Table2_c60_9 : NatCert :=
  (.leaf [0x816b2f037f612743042d517b0314320803058302381a54035a7602, 0x80015d67632104])

private theorem ok_Table2_c60_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb8840088a241200080104a08204100120 9 t_Table2_c60_9 = true := by
  decide

private def t_Table2_c60_10 : NatCert :=
  (.leaf [
    0x3e5a3214042d517b0308684a6e047f61274304816b2f03807c7603058302,
    0x36381a54045d67632104185e224c04])

private theorem ok_Table2_c60_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840498a641214084144a08605100120 10 t_Table2_c60_10 = true := by
  decide

private def t_Table2_c60_11 : NatCert :=
  .branch 64 t_Table2_c60_9 t_Table2_c60_10

private theorem ok_Table2_c60_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840498a641214094144a08605100120 10 t_Table2_c60_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9840498a641200080104a08605100120)
    (m2 := 0xb9840088a241200080104a08204100120)
    (m3 := 0xb8840088a241200080104a08204100120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_9 ok_Table2_c60_10

private def t_Table2_c60_12 : NatCert :=
  .branch 68 t_Table2_c60_8 t_Table2_c60_11

private theorem ok_Table2_c60_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840498a641214194144a08605100120 10 t_Table2_c60_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9840498a640210000040a08605100120)
    (m2 := 0xb9840088a600210000040a08601100120)
    (m3 := 0xa9840088a600210000040a08601100020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_8 ok_Table2_c60_11

private def t_Table2_c60_13 : NatCert :=
  .branch 44 t_Table2_c60_7 t_Table2_c60_12

private theorem ok_Table2_c60_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9840498a641214194144b08605100120 10 t_Table2_c60_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9840498a641214190000808201100120)
    (m2 := 0xb9840498a600210190000808201100020)
    (m3 := 0xb9840088a600210190000808201100020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_7 ok_Table2_c60_12

private def t_Table2_c60_14 : NatCert :=
  .branch 116 t_Table2_c60_6 t_Table2_c60_13

private theorem ok_Table2_c60_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498a641214194144b08605100120 10 t_Table2_c60_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa9800088a641214194144b08605100120)
    (m2 := 0xa9800088a241200184144b08605100120)
    (m3 := 0xa9800088a241200184040a08205100120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_6 ok_Table2_c60_13

private def t_Table2_c60_15 : NatCert :=
  .branch 98 t_Table2_c60_5 t_Table2_c60_14

private theorem ok_Table2_c60_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e641214194144b08605100120 10 t_Table2_c60_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb98400880241214194144b08605100120)
    (m2 := 0xa98400880241204090044b08605100120)
    (m3 := 0xa98400880241204090044b08601000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_5 ok_Table2_c60_14

private def t_Table2_c60_16 : NatCert :=
  .branch 48 t_Table2_c60_4 t_Table2_c60_15

private theorem ok_Table2_c60_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e641214194145b08605100120 10 t_Table2_c60_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9850498e641214184100208605100120)
    (m2 := 0xb9850498e200204184100208601000020)
    (m3 := 0xb9810498e200204184100208601000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_4 ok_Table2_c60_15

private def t_Table2_c60_17 : NatCert :=
  .branch 80 t_Table2_c60_3 t_Table2_c60_16

private theorem ok_Table2_c60_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e641314194145b08605100120 10 t_Table2_c60_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9850498a600000080145b08605100120)
    (m2 := 0xb9840098a600000080141a08205100120)
    (m3 := 0xb9840098a600000080141a08205000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_3 ok_Table2_c60_16

private def t_Table2_c60_18 : NatCert :=
  .branch 86 t_Table2_c60_2 t_Table2_c60_17

private theorem ok_Table2_c60_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e645314194145b08605100120 10 t_Table2_c60_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9850488a600200094145b08605100120)
    (m2 := 0xa9840488a600200084041a08205100120)
    (m3 := 0xa9840488a600200084041a08201000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_2 ok_Table2_c60_17

private def t_Table2_c60_19 : NatCert :=
  .branch 92 t_Table2_c60_1 t_Table2_c60_18

private theorem ok_Table2_c60_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e745314194145b08605100120 10 t_Table2_c60_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9850088a001200194145b08605100120)
    (m2 := 0xa9850088a001200180041b08605100120)
    (m3 := 0xa9850088a001200180041b08201000120) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_1 ok_Table2_c60_18

private def t_Table2_c60_20 : NatCert :=
  .branch 38 t_Table2_c60_0 t_Table2_c60_19

private theorem ok_Table2_c60_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e745314194145b0c605100120 10 t_Table2_c60_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb9850498e745314194000a00201000120)
    (m2 := 0xb9850498e704210094000a00201000020)
    (m3 := 0xb9840088a704210094000a00201000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c60_0 ok_Table2_c60_19

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_60`. -/
theorem Table2_132_chunk_60 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb9850498e745314194145b0c605100120 10 c = true :=
  ⟨t_Table2_c60_20, ok_Table2_c60_20⟩

private def t_Table2_c61_0 : NatCert :=
  (.leaf [0x09614327045e62026d67831f0468404a03632f3b0318541a034c7602, 0x0503070349734f2104])

private theorem ok_Table2_c61_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80048218e4010960908008082850002a8 9 t_Table2_c61_0 = true := by
  decide

private def t_Table2_c61_1 : NatCert :=
  (.leaf [0x1a8038035e36180367837349046d4361270403090705043076022f633b03, 0x211f026801])

private theorem ok_Table2_c61_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048218a4000020809418082850002a8 9 t_Table2_c61_1 = true := by
  decide

private def t_Table2_c61_2 : NatCert :=
  (.leaf [0x4a385c2204683e44620430405e0354360e1804744c8076042105022f3b02, 0x561a2c035a26140804])

private theorem ok_Table2_c61_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100500104545014114941904605104120 9 t_Table2_c61_2 = true := by
  decide

private def t_Table2_c61_3 : NatCert :=
  (.leaf [0x4f09276104831f023001434402632f3b03545a3618041a3e5c03, 0x0507020367214904])

private theorem ok_Table2_c61_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80000008a1410821848418082850002a8 9 t_Table2_c61_3 = true := by
  decide

private def t_Table2_c61_4 : NatCert :=
  (.leaf [0x2149734f0409436127048305024a224c03632f3b035e406e035a7602, 0x070167031f03])

private theorem ok_Table2_c61_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80048408a4400960908008086800002a8 9 t_Table2_c61_4 = true := by
  decide

private def t_Table2_c61_5 : NatCert :=
  (.leaf [0x07730903614f274304032105031f833b032f30026214025e183603807602, 0x676302])

private theorem ok_Table2_c61_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048008e4000800808418082811002a8 9 t_Table2_c61_5 = true := by
  decide

private def t_Table2_c61_6 : NatCert :=
  (.leaf [0x0321677304830502362c540e04094f432704182240031f2f3b03305a7603, 0x4901070802])

private theorem ok_Table2_c61_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8004800800410820908419086810043a8 9 t_Table2_c61_6 = true := by
  decide

private def t_Table2_c61_7 : NatCert :=
  (.leaf [0x6749037304614f432704225c5e4004830502632f3b033e3854034c807603, 0x211f02])

private theorem ok_Table2_c61_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048008a501092094900808680000028 9 t_Table2_c61_7 = true := by
  decide

private def t_Table2_c61_8 : NatCert :=
  (.leaf [0x73494f2104092743610483050226145a03632f3b0338542c0e04807602, 0x07011f670303])

private theorem ok_Table2_c61_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048008a04108208090090c2801042a8 9 t_Table2_c61_8 = true := by
  decide

private def t_Table2_c61_9 : NatCert :=
  (.leaf [0x21734f49040961432704830502632f3b0322684c03806e02380e02, 0x0701671f0303])

private theorem ok_Table2_c61_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90008418a0000920809008086800042a8 9 t_Table2_c61_9 = true := by
  decide

private def t_Table2_c61_10 : NatCert :=
  (.leaf [0x5c143e03388044560454360e18044c3076034f7302276302070502, 0x6e262c0368225e03])

private theorem ok_Table2_c61_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10048410850509010414110c4011040a0 9 t_Table2_c61_10 = true := by
  decide

private def t_Table2_c61_11 : NatCert :=
  (.leaf [
    0x4f432761044468266e04545e36180403070905042f633b034c307603,
    0x222102382c0e560483677349045c14803e04])

private theorem ok_Table2_c61_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418a50509218494190c6011042a8 10 t_Table2_c61_11 = true := by
  decide

private def t_Table2_c61_12 : NatCert :=
  .branch 31 t_Table2_c61_10 t_Table2_c61_11

private theorem ok_Table2_c61_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418a50509218494190c6811042a8 10 t_Table2_c61_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418a50509218494110c4011042a8)
    (m2 := 0x90048418a50509010414110c4011040a0)
    (m3 := 0x90048410850509010414110c4011040a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_10 ok_Table2_c61_11

private def t_Table2_c61_13 : NatCert :=
  .branch 90 t_Table2_c61_9 t_Table2_c61_12

private theorem ok_Table2_c61_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418a54509218494190c6811042a8 10 t_Table2_c61_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418a00009218494190c6811042a8)
    (m2 := 0x90008418a0000920809008086811042a8)
    (m3 := 0x90008418a0000920809008086800042a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_9 ok_Table2_c61_12

private def t_Table2_c61_14 : NatCert :=
  .branch 64 t_Table2_c61_8 t_Table2_c61_13

private theorem ok_Table2_c61_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418a54509219494190c6811042a8 10 t_Table2_c61_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418a54508208090090c6811042a8)
    (m2 := 0x90048008a04108208090090c2801042a8)
    (m3 := 0x90048008a04108208090090c2801042a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_8 ok_Table2_c61_13

private def t_Table2_c61_15 : NatCert :=
  .branch 8 t_Table2_c61_7 t_Table2_c61_14

private theorem ok_Table2_c61_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418a54509219494190c6811043a8 10 t_Table2_c61_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418a54509219494190c680000028)
    (m2 := 0x90048418a545092194900808680000028)
    (m3 := 0x90048418a501092094900808680000028) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_7 ok_Table2_c61_14

private def t_Table2_c61_16 : NatCert :=
  .branch 98 t_Table2_c61_6 t_Table2_c61_15

private theorem ok_Table2_c61_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418e54509219494190c6811043a8 10 t_Table2_c61_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048008004109219494190c6811043a8)
    (m2 := 0x80048008004108209084190c6811043a8)
    (m3 := 0x8004800800410820908419086810043a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_6 ok_Table2_c61_15

private def t_Table2_c61_17 : NatCert :=
  .branch 74 t_Table2_c61_5 t_Table2_c61_16

private theorem ok_Table2_c61_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418e54509619494190c6811043a8 10 t_Table2_c61_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418e40008008084190c6811043a8)
    (m2 := 0x90048008e4000800808418082811043a8)
    (m3 := 0x90048008e4000800808418082811002a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_5 ok_Table2_c61_16

private def t_Table2_c61_18 : NatCert :=
  .branch 26 t_Table2_c61_4 t_Table2_c61_17

private theorem ok_Table2_c61_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90048418e54509619494190c6851043a8 10 t_Table2_c61_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90048418e5450961949418086800002a8)
    (m2 := 0x90048418e5450960908008086800002a8)
    (m3 := 0x90048408a4400960908008086800002a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_4 ok_Table2_c61_17

private def t_Table2_c61_19 : NatCert :=
  .branch 116 t_Table2_c61_3 t_Table2_c61_18

private theorem ok_Table2_c61_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90058418e54509619494190c6851043a8 10 t_Table2_c61_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x80000008a54509619494190c6851043a8)
    (m2 := 0x80000008a14108218494190c6851043a8)
    (m3 := 0x80000008a1410821848418082851043a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_3 ok_Table2_c61_18

private def t_Table2_c61_20 : NatCert :=
  .branch 109 t_Table2_c61_2 t_Table2_c61_19

private theorem ok_Table2_c61_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90058618e54509619494190c6851043a8 10 t_Table2_c61_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90050010454509619494190c6851043a8)
    (m2 := 0x10050010454501411494190c6851043a8)
    (m3 := 0x1005001045450141149419046051043a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_2 ok_Table2_c61_19

private def t_Table2_c61_21 : NatCert :=
  .branch 80 t_Table2_c61_1 t_Table2_c61_20

private theorem ok_Table2_c61_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90058618e54519619494190c6851043a8 10 t_Table2_c61_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90058618a40000208094190c6851043a8)
    (m2 := 0x90048218a4000020809418082851043a8)
    (m3 := 0x90048218a4000020809418082850002a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_1 ok_Table2_c61_20

private def t_Table2_c61_22 : NatCert :=
  .branch 50 t_Table2_c61_0 t_Table2_c61_21

private theorem ok_Table2_c61_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90058618e54519619494590c6851043a8 10 t_Table2_c61_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x90058618e5451960908008082851043a8)
    (m2 := 0x90058618e4010960908008082850002a8)
    (m3 := 0x80048218e4010960908008082850002a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c61_0 ok_Table2_c61_21

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_61`. -/
theorem Table2_132_chunk_61 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x90058618e54519619494590c6851043a8 10 c = true :=
  ⟨t_Table2_c61_22, ok_Table2_c61_22⟩

private def t_Table2_c62_0 : NatCert :=
  (.leaf [0x54365a031a383e1404564c2203767c024701302f024903027901])

private theorem ok_Table2_c62_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x12400000045012804141800404100008 8 t_Table2_c62_0 = true := by
  decide

private def t_Table2_c62_1 : NatCert :=
  (.leaf [0x2f113b81045a014729530b0405072341044c2202214903037c7602837902])

private theorem ok_Table2_c62_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12400000040812820800820e000208a8 8 t_Table2_c62_1 = true := by
  decide

private def t_Table2_c62_2 : NatCert :=
  (.leaf [0x050723410454367c18045a14560338223e03214903034c307603837902, 0x2f113b81044729530b04])

private theorem ok_Table2_c62_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12400000045812824941820e011208a8 9 t_Table2_c62_2 = true := by
  decide

private def t_Table2_c62_3 : NatCert :=
  .branch 26 t_Table2_c62_1 t_Table2_c62_2

private theorem ok_Table2_c62_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12400000045812824941820e051208a8 9 t_Table2_c62_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12400000045812824941820e000208a8)
    (m2 := 0xa12400000045812820800820e000208a8)
    (m3 := 0xa12400000040812820800820e000208a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_1 ok_Table2_c62_2

private def t_Table2_c62_4 : NatCert :=
  .branch 23 t_Table2_c62_0 t_Table2_c62_3

private theorem ok_Table2_c62_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12400000045812824941820e059208a8 9 t_Table2_c62_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12400000045812824941800404100008)
    (m2 := 0xa12400000045812804141800404100008)
    (m3 := 0xa12400000045012804141800404100008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_0 ok_Table2_c62_3

private def t_Table2_c62_5 : NatCert :=
  (.leaf [0x18365e0317052341042f073b110447530b2904807c760381210303837902, 0x3201301a1403])

private theorem ok_Table2_c62_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12400000400800820845820a059208a8 9 t_Table2_c62_5 = true := by
  decide

private def t_Table2_c62_6 : NatCert :=
  (.leaf [0x40684c5e042f3b811104050723410447530b29047c760221490303837902, 0x170118541a03])

private theorem ok_Table2_c62_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12400100401812830800820a058208a8 9 t_Table2_c62_6 = true := by
  decide

private def t_Table2_c62_7 : NatCert :=
  (.leaf [0x812f3b11040547290b0422685c400421490303140802744c807604837902, 0x2307174104])

private theorem ok_Table2_c62_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb02500100100012830800820e009209a8 9 t_Table2_c62_7 = true := by
  decide

private def t_Table2_c62_8 : NatCert :=
  (.leaf [0x5e1802363026037c7602813b023e0179014901])

private theorem ok_Table2_c62_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x212400000400002004841004001000000 8 t_Table2_c62_8 = true := by
  decide

private def t_Table2_c62_9 : NatCert :=
  (.leaf [0x4c5c5e03181402807c7603404402813b0249017901])

private theorem ok_Table2_c62_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312400000500012110800000001100000 8 t_Table2_c62_9 = true := by
  decide

private def t_Table2_c62_10 : NatCert :=
  (.leaf [0x404c5e30041a383e44043608180e04807c7603813b0279014901, 0x145c5a50047426226804])

private theorem ok_Table2_c62_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312500100540112114941004405104100 9 t_Table2_c62_10 = true := by
  decide

private def t_Table2_c62_11 : NatCert :=
  .branch 44 t_Table2_c62_9 t_Table2_c62_10

private theorem ok_Table2_c62_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312500100540112114941104405104100 9 t_Table2_c62_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x312500100540112110800000001104100)
    (m2 := 0x312500100500012110800000001100000)
    (m3 := 0x312400000500012110800000001100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_9 ok_Table2_c62_10

private def t_Table2_c62_12 : NatCert :=
  .branch 86 t_Table2_c62_8 t_Table2_c62_11

private theorem ok_Table2_c62_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x312500100544112114941104405104100 9 t_Table2_c62_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x312500000400002014941104405104100)
    (m2 := 0x212400000400002004841004005104100)
    (m3 := 0x212400000400002004841004001000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_8 ok_Table2_c62_11

private def t_Table2_c62_13 : NatCert :=
  (.leaf [0x53470b290423212203405e4c740407490303505a02767c02837902, 0x17811103412f3b03])

private theorem ok_Table2_c62_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12500000440912830800820e00820888 9 t_Table2_c62_13 = true := by
  decide

private def t_Table2_c62_14 : NatCert :=
  (.leaf [0x0b47530329232f031408265a04382c0e0321490303837902807602, 0x81011707113b04])

private theorem ok_Table2_c62_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb02400000040802800900924a00924988 9 t_Table2_c62_14 = true := by
  decide

private def t_Table2_c62_15 : NatCert :=
  (.leaf [0x3b4741032f530b1104303602140e02085a440380767c0307490303837902, 0x81172903])

private theorem ok_Table2_c62_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12400000040802920841820000924988 9 t_Table2_c62_15 = true := by
  decide

private def t_Table2_c62_16 : NatCert :=
  (.leaf [0x47833b4104532f290b044c76027c5e02805c3e3804490302217902, 0x810117231103])

private theorem ok_Table2_c62_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12400000500812824900820a00820808 9 t_Table2_c62_16 = true := by
  decide

private def t_Table2_c62_17 : NatCert :=
  (.leaf [0x2f3b0741044753290b0421490303380e02744c6803837902807c02, 0x810117231103])

private theorem ok_Table2_c62_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12100100000812820900820a00824888 9 t_Table2_c62_17 = true := by
  decide

private def t_Table2_c62_18 : NatCert :=
  (.leaf [0x5c0117072341044729530b042f30023e440236187c0321490303837902, 0x113b8103])

private theorem ok_Table2_c62_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xa12000000100802924841820a01820888 9 t_Table2_c62_18 = true := by
  decide

private def t_Table2_c62_19 : NatCert :=
  (.leaf [0x53470b29041723074104565c500e043e684403187c0221490303837902, 0x8038023b811103])

private theorem ok_Table2_c62_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12000100104902924900020a01824888 9 t_Table2_c62_19 = true := by
  decide

private def t_Table2_c62_20 : NatCert :=
  (.leaf [
    0x53470b29042f23074104364c5e180426684403807c760321490303837902,
    0x383e145c04173b81110450560e2c04])

private theorem ok_Table2_c62_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12400100504912924940924a01924888 10 t_Table2_c62_20 = true := by
  decide

private def t_Table2_c62_21 : NatCert :=
  .branch 48 t_Table2_c62_19 t_Table2_c62_20

private theorem ok_Table2_c62_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12400100504912924941924a01924888 10 t_Table2_c62_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12400100504912924900020a01924888)
    (m2 := 0xb12400100104902924900020a01824888)
    (m3 := 0xb12000100104902924900020a01824888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_19 ok_Table2_c62_20

private def t_Table2_c62_22 : NatCert :=
  .branch 116 t_Table2_c62_18 t_Table2_c62_21

private theorem ok_Table2_c62_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100504912924941924a01924888 10 t_Table2_c62_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12000000504912924941924a01924888)
    (m2 := 0xa12000000100802924941924a01924888)
    (m3 := 0xa12000000100802924841820a01924888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_18 ok_Table2_c62_21

private def t_Table2_c62_23 : NatCert :=
  .branch 90 t_Table2_c62_17 t_Table2_c62_22

private theorem ok_Table2_c62_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912924941924a01924888 10 t_Table2_c62_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100000812924941924a01924888)
    (m2 := 0xb12100100000812820900820a01924888)
    (m3 := 0xb12100100000812820900820a00824888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_17 ok_Table2_c62_22

private def t_Table2_c62_24 : NatCert :=
  .branch 8 t_Table2_c62_16 t_Table2_c62_23

private theorem ok_Table2_c62_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912924941924a01924988 10 t_Table2_c62_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100544912924941924a00820808)
    (m2 := 0xb12500100544912924900820a00820808)
    (m3 := 0xb12500100500812824900820a00820808) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_16 ok_Table2_c62_23

private def t_Table2_c62_25 : NatCert :=
  .branch 34 t_Table2_c62_15 t_Table2_c62_24

private theorem ok_Table2_c62_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912924941924e01924988 10 t_Table2_c62_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100544912924941820000924988)
    (m2 := 0xb12500100540802920841820000924988)
    (m3 := 0xb12400000040802920841820000924988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_15 ok_Table2_c62_24

private def t_Table2_c62_26 : NatCert :=
  .branch 64 t_Table2_c62_14 t_Table2_c62_25

private theorem ok_Table2_c62_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912934941924e01924988 10 t_Table2_c62_26 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100544802800900924e01924988)
    (m2 := 0xb12400000040802800900924a00924988)
    (m3 := 0xb02400000040802800900924a00924988) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_14 ok_Table2_c62_25

private def t_Table2_c62_27 : NatCert :=
  .branch 26 t_Table2_c62_13 t_Table2_c62_26

private theorem ok_Table2_c62_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912934941924e05924988 10 t_Table2_c62_27 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100544912934941820e00820888)
    (m2 := 0xb12500100544912830800820e00820888)
    (m3 := 0xb12500000440912830800820e00820888) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_13 ok_Table2_c62_26

private def t_Table2_c62_28 : NatCert :=
  .branch 5 t_Table2_c62_12 t_Table2_c62_27

private theorem ok_Table2_c62_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100544912934941924e059249a8 10 t_Table2_c62_28 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100544912934941924e05104100)
    (m2 := 0xb12500100544912934941104405104100)
    (m3 := 0xb12500100544112114941104405104100) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_12 ok_Table2_c62_27

private def t_Table2_c62_29 : NatCert :=
  .branch 84 t_Table2_c62_7 t_Table2_c62_28

private theorem ok_Table2_c62_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100545912934941924e059249a8 10 t_Table2_c62_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100100012834941924e059249a8)
    (m2 := 0xb02500100100012830800820e059249a8)
    (m3 := 0xb02500100100012830800820e009209a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_7 ok_Table2_c62_28

private def t_Table2_c62_30 : NatCert :=
  .branch 50 t_Table2_c62_6 t_Table2_c62_29

private theorem ok_Table2_c62_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100545912934945924e059249a8 10 t_Table2_c62_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100545912830800820a059249a8)
    (m2 := 0xb12500100401812830800820a058208a8)
    (m3 := 0xa12400100401812830800820a058208a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_6 ok_Table2_c62_29

private def t_Table2_c62_31 : NatCert :=
  .branch 74 t_Table2_c62_5 t_Table2_c62_30

private theorem ok_Table2_c62_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12500100545916934945924e059249a8 10 t_Table2_c62_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xb12500100400800820845924e059249a8)
    (m2 := 0xb12400000400800820845820a059249a8)
    (m3 := 0xb12400000400800820845820a059208a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_5 ok_Table2_c62_30

private def t_Table2_c62_32 : NatCert :=
  .branch 110 t_Table2_c62_4 t_Table2_c62_31

private theorem ok_Table2_c62_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12504100545916934945924e059249a8 10 t_Table2_c62_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa12400000045916934945924e059249a8)
    (m2 := 0xa12400000045812824945924e059249a8)
    (m3 := 0xa12400000045812824941820e059249a8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c62_4 ok_Table2_c62_31

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_62`. -/
theorem Table2_132_chunk_62 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb12504100545916934945924e059249a8 10 c = true :=
  ⟨t_Table2_c62_32, ok_Table2_c62_32⟩

private def t_Table2_c63_0 : NatCert :=
  (.leaf [0x5f015e367c1804266e02307602730149431f030705023e01])

private theorem ok_Table2_c63_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10484000c000020840410040810000a0 8 t_Table2_c63_0 = true := by
  decide

private def t_Table2_c63_1 : NatCert :=
  (.leaf [0x3618021a62025e5f021432027301431f02070502])

private theorem ok_Table2_c63_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80004c000000800440000851000a0 7 t_Table2_c63_1 = true := by
  decide

private def t_Table2_c63_2 : NatCert :=
  (.leaf [0x5f015e6e4003223202730149431f03070502])

private theorem ok_Table2_c63_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84000c000020900040004800000a0 7 t_Table2_c63_2 = true := by
  decide

private def t_Table2_c63_3 : NatCert :=
  (.leaf [0x5e5f025c403e03180e02730149431f03070502])

private theorem ok_Table2_c63_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80000d000020940000000810040a0 7 t_Table2_c63_3 = true := by
  decide

private def t_Table2_c63_4 : NatCert :=
  (.leaf [0x2240025c62023e3854035e5f02431f024973020501])

private theorem ok_Table2_c63_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x80004d01002094100000480000020 7 t_Table2_c63_4 = true := by
  decide

private def t_Table2_c63_5 : NatCert :=
  (.leaf [0x6e446840043e5c6214040e361854045e5f02730149431f03070502, 0x38222c3204])

private theorem ok_Table2_c63_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84104d010021941441004811040a0 8 t_Table2_c63_5 = true := by
  decide

private def t_Table2_c63_6 : NatCert :=
  .branch 8 t_Table2_c63_4 t_Table2_c63_5

private theorem ok_Table2_c63_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84104d010021941441004811041a0 8 t_Table2_c63_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84104d01002194144100480000020)
    (m2 := 0x84104d01002194100000480000020)
    (m3 := 0x84104d01002094100000480000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_4 ok_Table2_c63_5

private def t_Table2_c63_7 : NatCert :=
  .branch 38 t_Table2_c63_3 t_Table2_c63_6

private theorem ok_Table2_c63_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84104d010021941441044811041a0 8 t_Table2_c63_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84104d010021940000000810041a0)
    (m2 := 0x84104d000020940000000810040a0)
    (m3 := 0x80000d000020940000000810040a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_3 ok_Table2_c63_6

private def t_Table2_c63_8 : NatCert :=
  .branch 26 t_Table2_c63_2 t_Table2_c63_7

private theorem ok_Table2_c63_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84104d010021941441044851041a0 8 t_Table2_c63_8 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84104d010021941440004800000a0)
    (m2 := 0x84104d010020900040004800000a0)
    (m3 := 0x84000c000020900040004800000a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_2 ok_Table2_c63_7

private def t_Table2_c63_9 : NatCert :=
  .branch 74 t_Table2_c63_1 t_Table2_c63_8

private theorem ok_Table2_c63_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x84104d010061941441044851041a0 8 t_Table2_c63_9 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84104c000000800441044851041a0)
    (m2 := 0x80004c000000800440000851041a0)
    (m3 := 0x80004c000000800440000851000a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_1 ok_Table2_c63_8

private def t_Table2_c63_10 : NatCert :=
  (.leaf [0x3032021a14620336187c035e5f027301431f02070502])

private theorem ok_Table2_c63_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10080004c000000800450000851000a0 8 t_Table2_c63_10 = true := by
  decide

private def t_Table2_c63_11 : NatCert :=
  (.leaf [0x4c015f015e7c02405c3e03180e02730149431f03070502])

private theorem ok_Table2_c63_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10080000d000120940000000810040a0 8 t_Table2_c63_11 = true := by
  decide

private def t_Table2_c63_12 : NatCert :=
  (.leaf [0x082c02323e44031a380e1404730149431f03070502])

private theorem ok_Table2_c63_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x800000000021841041000841041a0 8 t_Table2_c63_12 = true := by
  decide

private def t_Table2_c63_13 : NatCert :=
  (.leaf [0x38013e4022035c624c03547c025f01431f024973020501])

private theorem ok_Table2_c63_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10080004901012094100000480000020 8 t_Table2_c63_13 = true := by
  decide

private def t_Table2_c63_14 : NatCert :=
  (.leaf [0x3e446203684c2203305a025f01730143491f03070502407c02])

private theorem ok_Table2_c63_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x100801048400121940010004800000a0 8 t_Table2_c63_14 = true := by
  decide

private def t_Table2_c63_15 : NatCert :=
  (.leaf [0x6844626e045c40224c043654187c045f0174730249431f03070502, 0x2c3e1a38041432305a04])

private theorem ok_Table2_c63_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x101841049410121941451004851000a0 9 t_Table2_c63_15 = true := by
  decide

private def t_Table2_c63_16 : NatCert :=
  .branch 14 t_Table2_c63_14 t_Table2_c63_15

private theorem ok_Table2_c63_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x101841049410121941451004851040a0 9 t_Table2_c63_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x101841049410121941451004800000a0)
    (m2 := 0x101841049410121940010004800000a0)
    (m3 := 0x101841048400121940010004800000a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_14 ok_Table2_c63_15

private def t_Table2_c63_17 : NatCert :=
  .branch 8 t_Table2_c63_13 t_Table2_c63_16

private theorem ok_Table2_c63_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x101841049410121941451004851041a0 9 t_Table2_c63_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10184104941012194145100480000020)
    (m2 := 0x10184104941012194100000480000020)
    (m3 := 0x10184104901012094100000480000020) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_13 ok_Table2_c63_16

private def t_Table2_c63_18 : NatCert :=
  .branch 94 t_Table2_c63_12 t_Table2_c63_17

private theorem ok_Table2_c63_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10184104d410121941451004851041a0 9 t_Table2_c63_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x101800000000021941451004851041a0)
    (m2 := 0x800000000021841041004851041a0)
    (m3 := 0x800000000021841041000841041a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_12 ok_Table2_c63_17

private def t_Table2_c63_19 : NatCert :=
  .branch 38 t_Table2_c63_11 t_Table2_c63_18

private theorem ok_Table2_c63_19 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10184104d410121941451044851041a0 9 t_Table2_c63_19 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10184104d410121940000000810041a0)
    (m2 := 0x10184104d000120940000000810040a0)
    (m3 := 0x10080000d000120940000000810040a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_11 ok_Table2_c63_18

private def t_Table2_c63_20 : NatCert :=
  .branch 74 t_Table2_c63_10 t_Table2_c63_19

private theorem ok_Table2_c63_20 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10184104d410161941451044851041a0 9 t_Table2_c63_20 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10184104c000000800451044851041a0)
    (m2 := 0x10080004c000000800450000851041a0)
    (m3 := 0x10080004c000000800450000851000a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_10 ok_Table2_c63_19

private def t_Table2_c63_21 : NatCert :=
  .branch 118 t_Table2_c63_9 t_Table2_c63_20

private theorem ok_Table2_c63_21 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10584104d410161941451044851041a0 9 t_Table2_c63_21 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x84104d410161941451044851041a0)
    (m2 := 0x84104d010061941451044851041a0)
    (m3 := 0x84104d010061941441044851041a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_9 ok_Table2_c63_20

private def t_Table2_c63_22 : NatCert :=
  .branch 86 t_Table2_c63_0 t_Table2_c63_21

private theorem ok_Table2_c63_22 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x10584104d450161941451044851041a0 9 t_Table2_c63_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10584000c000020941451044851041a0)
    (m2 := 0x10484000c000020840410040851041a0)
    (m3 := 0x10484000c000020840410040810000a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_0 ok_Table2_c63_21

private def t_Table2_c63_23 : NatCert :=
  (.leaf [0x266e025e367c18047d5f436b0407052f110430760283651f0349217303, 0x3e01])

private theorem ok_Table2_c63_23 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830484820c000020840418042810200a0 9 t_Table2_c63_23 = true := by
  decide

private def t_Table2_c63_24 : NatCert :=
  (.leaf [0x072f0511044c01431f025e40187c044973210308686e03305a7603, 0x7d83025f6b6503])

private theorem ok_Table2_c63_24 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830484920c400120900018002810201a0 9 t_Table2_c63_24 = true := by
  decide

private def t_Table2_c63_25 : NatCert :=
  (.leaf [0x5f436b070449831f65042f30021a44025436187c04051121035a3e5c03, 0x7d01])

private theorem ok_Table2_c63_25 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8300008209410021840418002850200a0 9 t_Table2_c63_25 = true := by
  decide

private def t_Table2_c63_26 : NatCert :=
  (.leaf [0x5e18025f6b074304831f6503141a6203303632032173027c807603, 0x7d01052f1103])

private theorem ok_Table2_c63_26 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930480824c000000800458002851200a0 9 t_Table2_c63_26 = true := by
  decide

private def t_Table2_c63_27 : NatCert :=
  (.leaf [0x07052f1104831f6503492173037d7c025e22404c046e32025a7602, 0x5f6b4303])

private theorem ok_Table2_c63_27 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x830484820c400120900048006800200a0 9 t_Table2_c63_27 = true := by
  decide

private def t_Table2_c63_28 : NatCert :=
  (.leaf [0x0511025f076b43042f1f02492173038062024c684022047d7c026e0e02, 0x836502])

private theorem ok_Table2_c63_28 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9300849248000120900008006800240a0 9 t_Table2_c63_28 = true := by
  decide

private def t_Table2_c63_29 : NatCert :=
  (.leaf [
    0x0818140e047d5f436b04072f05110483651f0349217303807c7603,
    0x2c26326e045e365430045c404c2204683e446204])

private theorem ok_Table2_c63_29 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930484924d010121940459046811241a0 10 t_Table2_c63_29 = true := by
  decide

private def t_Table2_c63_30 : NatCert :=
  .branch 90 t_Table2_c63_28 t_Table2_c63_29

private theorem ok_Table2_c63_30 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930484924d410121940459046811241a0 10 t_Table2_c63_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9304849248000121940459046811241a0)
    (m2 := 0x9300849248000120900008006811241a0)
    (m3 := 0x9300849248000120900008006800240a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_28 ok_Table2_c63_29

private def t_Table2_c63_31 : NatCert :=
  .branch 26 t_Table2_c63_27 t_Table2_c63_30

private theorem ok_Table2_c63_31 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930484924d410121940459046851241a0 10 t_Table2_c63_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930484924d410121940458006800200a0)
    (m2 := 0x930484924d410120900048006800200a0)
    (m3 := 0x930484820c400120900048006800200a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_27 ok_Table2_c63_30

private def t_Table2_c63_32 : NatCert :=
  .branch 74 t_Table2_c63_26 t_Table2_c63_31

private theorem ok_Table2_c63_32 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930484924d410161940459046851241a0 10 t_Table2_c63_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930484924c000000800459046851241a0)
    (m2 := 0x930480824c000000800458002851241a0)
    (m3 := 0x930480824c000000800458002851200a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_26 ok_Table2_c63_31

private def t_Table2_c63_33 : NatCert :=
  .branch 116 t_Table2_c63_25 t_Table2_c63_32

private theorem ok_Table2_c63_33 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930584924d410161940459046851241a0 10 t_Table2_c63_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x830000820d410161940459046851241a0)
    (m2 := 0x8300008209410021840459046851241a0)
    (m3 := 0x8300008209410021840418002851241a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_25 ok_Table2_c63_32

private def t_Table2_c63_34 : NatCert :=
  .branch 56 t_Table2_c63_24 t_Table2_c63_33

private theorem ok_Table2_c63_34 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930584924d410161941459046851241a0 10 t_Table2_c63_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930584924d410120900018006851241a0)
    (m2 := 0x930584920c400120900018002810201a0)
    (m3 := 0x830484920c400120900018002810201a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_24 ok_Table2_c63_33

private def t_Table2_c63_35 : NatCert :=
  .branch 86 t_Table2_c63_23 t_Table2_c63_34

private theorem ok_Table2_c63_35 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x930584924d450161941459046851241a0 10 t_Table2_c63_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x930584820c000020941459046851241a0)
    (m2 := 0x830484820c000020840418042851241a0)
    (m3 := 0x830484820c000020840418042810200a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_23 ok_Table2_c63_34

private def t_Table2_c63_36 : NatCert :=
  .branch 129 t_Table2_c63_22 t_Table2_c63_35

private theorem ok_Table2_c63_36 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb30584924d450161941459046851241a0 10 t_Table2_c63_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x10584924d450161941459046851241a0)
    (m2 := 0x10584104d450161941459046851241a0)
    (m3 := 0x10584104d450161941451046851241a0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c63_22 ok_Table2_c63_35

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_63`. -/
theorem Table2_132_chunk_63 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xb30584924d450161941459046851241a0 10 c = true :=
  ⟨t_Table2_c63_36, ok_Table2_c63_36⟩

private def t_Table2_c64_0 : NatCert :=
  (.leaf [0x1f09030343272d7f044f656b03073b11037c361803307602266e023e01, 0x497d8303])

private theorem ok_Table2_c64_0 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b040482000008208484120c081020288 9 t_Table2_c64_0 = true := by
  decide

private def t_Table2_c64_1 : NatCert :=
  (.leaf [0x837f021f0903037d7c024f656b03432d4903804c7603403e02180e02, 0x11073b03])

private theorem ok_Table2_c64_1 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0400820000092094800200081024288 9 t_Table2_c64_1 = true := by
  decide

private def t_Table2_c64_2 : NatCert :=
  (.leaf [0x8038021a6802367c18031f7f83032d09270304307602073b1103656b02, 0x7d494303])

private theorem ok_Table2_c64_2 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0400920000002080941208085020288 9 t_Table2_c64_2 = true := by
  decide

private def t_Table2_c64_3 : NatCert :=
  (.leaf [0x837f1f0362014c2240037d3b1103272d03034f656b033e385403807c7603, 0x434902])

private theorem ok_Table2_c64_3 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0400824001092094900208480020008 9 t_Table2_c64_3 = true := by
  decide

private def t_Table2_c64_4 : NatCert :=
  (.leaf [0x4443024c4018031462021f7f830309270303807c7603073b11034f656b03, 0x7d4902])

private theorem ok_Table2_c64_4 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0400824000092190800008081120288 9 t_Table2_c64_4 = true := by
  decide

private def t_Table2_c64_5 : NatCert :=
  (.leaf [0x091f03034f6b650343272d7f0432017c36180380141a6204307602, 0x1107027d3b8303])

private theorem ok_Table2_c64_5 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0400824000080080845208085120288 9 t_Table2_c64_5 = true := by
  decide

private def t_Table2_c64_6 : NatCert :=
  (.leaf [0x070903031f3b83034f656b032d2711035a30023618540e0440226803, 0x49437d03])

private theorem ok_Table2_c64_6 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x820000920041082090841208481024288 9 t_Table2_c64_6 = true := by
  decide

private def t_Table2_c64_7 : NatCert :=
  (.leaf [0x14740e03184c22031f837f032d092703044f656b037c7602073b1103, 0x7d4902363002])

private theorem ok_Table2_c64_7 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0500820000092000841208481124288 9 t_Table2_c64_7 = true := by
  decide

private def t_Table2_c64_8 : NatCert :=
  (.leaf [0x3e322203381a1462041f837f0327092d03044f656b0368406e037d3b1103, 0x434907030e18365404])

private theorem ok_Table2_c64_8 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8a0004924001082094944208485124288 9 t_Table2_c64_8 = true := by
  decide

private def t_Table2_c64_9 : NatCert :=
  (.leaf [
    0x32740e6e041f837f033654187c042d09270304073b11034f656b03,
    0x7d494303623e381a0440684c220414305a03])

private theorem ok_Table2_c64_9 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0104924041092094945208485124288 10 t_Table2_c64_9 = true := by
  decide

private def t_Table2_c64_10 : NatCert :=
  .branch 118 t_Table2_c64_8 t_Table2_c64_9

private theorem ok_Table2_c64_10 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0504924041092094945208485124288 10 t_Table2_c64_10 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8a0004924041092094945208485124288)
    (m2 := 0x8a0004924001082094945208485124288)
    (m3 := 0x8a0004924001082094944208485124288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_8 ok_Table2_c64_9

private def t_Table2_c64_11 : NatCert :=
  .branch 68 t_Table2_c64_7 t_Table2_c64_10

private theorem ok_Table2_c64_11 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x8b0504924041092194945208485124288 10 t_Table2_c64_11 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x8b0504924040092000841208485124288)
    (m2 := 0x8b0500820000092000841208481124288)
    (m3 := 0x8b0500820000092000841208481124288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_7 ok_Table2_c64_10

private def t_Table2_c64_12 : NatCert :=
  .branch 128 t_Table2_c64_6 t_Table2_c64_11

private theorem ok_Table2_c64_12 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0504924041092194945208485124288 10 t_Table2_c64_12 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x820000924041092194945208485124288)
    (m2 := 0x820000920041082194945208485124288)
    (m3 := 0x820000920041082090841208485124288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_6 ok_Table2_c64_11

private def t_Table2_c64_13 : NatCert :=
  .branch 74 t_Table2_c64_5 t_Table2_c64_12

private theorem ok_Table2_c64_13 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0504924041096194945208485124288 10 t_Table2_c64_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0504924000080080845208485124288)
    (m2 := 0x9b0400824000080080845208085124288)
    (m3 := 0x9b0400824000080080845208085120288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_5 ok_Table2_c64_12

private def t_Table2_c64_14 : NatCert :=
  .branch 44 t_Table2_c64_4 t_Table2_c64_13

private theorem ok_Table2_c64_14 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0504924041096194945308485124288 10 t_Table2_c64_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0504924041096190800008081124288)
    (m2 := 0x9b0504924000092190800008081120288)
    (m3 := 0x9b0400824000092190800008081120288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_4 ok_Table2_c64_13

private def t_Table2_c64_15 : NatCert :=
  .branch 8 t_Table2_c64_3 t_Table2_c64_14

private theorem ok_Table2_c64_15 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0504924041096194945308485124388 10 t_Table2_c64_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0504924041096194945308480020008)
    (m2 := 0x9b0504924041096194900208480020008)
    (m3 := 0x9b0504924001092094900208480020008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_3 ok_Table2_c64_14

private def t_Table2_c64_16 : NatCert :=
  .branch 80 t_Table2_c64_2 t_Table2_c64_15

private theorem ok_Table2_c64_16 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b0504924041196194945308485124388 10 t_Table2_c64_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0504920000002080945308485124388)
    (m2 := 0x9b0400920000002080941208085124388)
    (m3 := 0x9b0400920000002080941208085020288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_2 ok_Table2_c64_15

private def t_Table2_c64_17 : NatCert :=
  .branch 38 t_Table2_c64_1 t_Table2_c64_16

private theorem ok_Table2_c64_17 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b050492404119619494530c485124388 10 t_Table2_c64_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b0504924041196194800200081024388)
    (m2 := 0x9b0504924000092094800200081024288)
    (m3 := 0x9b0400820000092094800200081024288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_1 ok_Table2_c64_16

private def t_Table2_c64_18 : NatCert :=
  .branch 86 t_Table2_c64_0 t_Table2_c64_17

private theorem ok_Table2_c64_18 :
    checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b050492404519619494530c485124388 10 t_Table2_c64_18 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x9b050482000008209494530c485124388)
    (m2 := 0x8b040482000008208484120c085124388)
    (m3 := 0x8b040482000008208484120c081020288) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c64_0 ok_Table2_c64_17

/-- Verified branch-and-bound certificate chunk `Table2_132_chunk_64`. -/
theorem Table2_132_chunk_64 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b050492404519619494530c485124388 10 c = true :=
  ⟨t_Table2_c64_18, ok_Table2_c64_18⟩

end ForbiddenDifferences
