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
# Branch-and-Bound Certificates for Table2 (Part 2)

Kernel-verified branch-and-bound upper-bound certificate chunks.
-/

public section

namespace ForbiddenDifferences

private def t_Table2_c4_0 : NatCert :=
  (.leaf [0x17011567021a2002185e02])

private theorem ok_Table2_c4_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x80400000000000000105a00000 6 t_Table2_c4_0 = true := by
  decide

private def t_Table2_c4_1 : NatCert :=
  (.leaf [0x3d0367035f01650d47035e18022001363802])

private theorem ok_Table2_c4_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa0c00000802140000101002008 6 t_Table2_c4_1 = true := by
  decide

private def t_Table2_c4_2 : NatCert :=
  (.leaf [0x0f615567040315270904650d5f1704493d434704185e02212002361a3803])

private theorem ok_Table2_c4_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c02002882140008305a0a208 7 t_Table2_c4_2 = true := by
  decide

private def t_Table2_c4_3 : NatCert :=
  .branch 27 t_Table2_c4_1 t_Table2_c4_2

private theorem ok_Table2_c4_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c0200288214000830da0a208 7 t_Table2_c4_3 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2c02002882140000101002008)
    (m2 := 0xa2c02000802140000101002008)
    (m3 := 0xa0c00000802140000101002008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_1 ok_Table2_c4_2

private def t_Table2_c4_4 : NatCert :=
  .branch 55 t_Table2_c4_0 t_Table2_c4_3

private theorem ok_Table2_c4_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c020028821c000830da0a208 7 t_Table2_c4_4 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2c0200000000000030da0a208)
    (m2 := 0x80400000000000000105a00000)
    (m3 := 0x80400000000000000105a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_0 ok_Table2_c4_3

private def t_Table2_c4_5 : NatCert :=
  (.leaf [0x5a3202362c0e54041822400308090227511703])

private theorem ok_Table2_c4_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x41200010044108401804300 6 t_Table2_c4_5 = true := by
  decide

private def t_Table2_c4_6 : NatCert :=
  (.leaf [0x3638262c041a0e08140420543e440422405e4c041817022709516104, 0x56325a5c04])

private theorem ok_Table2_c4_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x254521011414410c505904300 7 t_Table2_c4_6 = true := by
  decide

private def t_Table2_c4_7 : NatCert :=
  .branch 98 t_Table2_c4_5 t_Table2_c4_6

private theorem ok_Table2_c4_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x654521011414410c505904300 7 t_Table2_c4_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4121011414410c505904300)
    (m2 := 0x4120001004410c505904300)
    (m3 := 0x41200010044108401804300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_5 ok_Table2_c4_6

private def t_Table2_c4_8 : NatCert :=
  (.leaf [0x5e404c032238025c3e6220041517023d4702])

private theorem ok_Table2_c4_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4500010816100000500a00000 6 t_Table2_c4_8 = true := by
  decide

private def t_Table2_c4_9 : NatCert :=
  (.leaf [0x5c6202225e4c40043e2054034f01670115511703])

private theorem ok_Table2_c4_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x84501290014000000500a00000 6 t_Table2_c4_9 = true := by
  decide

private def t_Table2_c4_10 : NatCert :=
  (.leaf [0x5c6220035e224c40043854025f0d025101171b02])

private theorem ok_Table2_c4_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4d01210010100000508802000 6 t_Table2_c4_10 = true := by
  decide

private def t_Table2_c4_11 : NatCert :=
  (.leaf [0x62015c5e4c40046143025f650d033e385403475102])

private theorem ok_Table2_c4_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d01210894100000000002000 6 t_Table2_c4_11 = true := by
  decide

private def t_Table2_c4_12 : NatCert :=
  (.leaf [0x15271b1704510f6703045c6220035e224c40040d6547033e385403, 0x614f435f04])

private theorem ok_Table2_c4_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d01290894100008508a0a008 7 t_Table2_c4_12 = true := by
  decide

private def t_Table2_c4_13 : NatCert :=
  .branch 33 t_Table2_c4_11 t_Table2_c4_12

private theorem ok_Table2_c4_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d01290894100008708a0a008 7 t_Table2_c4_13 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d01290894100000000002008)
    (m2 := 0xa6d01210894100000000002000)
    (m3 := 0x26d01210894100000000002000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_11 ok_Table2_c4_12

private def t_Table2_c4_14 : NatCert :=
  .branch 61 t_Table2_c4_10 t_Table2_c4_13

private theorem ok_Table2_c4_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d01290896100008708a0a008 7 t_Table2_c4_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d01210010100008708a0a008)
    (m2 := 0x4d01210010100000508802008)
    (m3 := 0x4d01210010100000508802000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_10 ok_Table2_c4_13

private def t_Table2_c4_15 : NatCert :=
  .branch 55 t_Table2_c4_9 t_Table2_c4_14

private theorem ok_Table2_c4_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d01290896180008708a0a008 7 t_Table2_c4_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d01290014000000708a0a008)
    (m2 := 0x84501290014000000500a00000)
    (m3 := 0x84501290014000000500a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_9 ok_Table2_c4_14

private def t_Table2_c4_16 : NatCert :=
  .branch 85 t_Table2_c4_8 t_Table2_c4_15

private theorem ok_Table2_c4_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d03290896180008708a0a008 7 t_Table2_c4_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4500010816180008708a0a008)
    (m2 := 0x4500010816100000508a0a008)
    (m3 := 0x4500010816100000500a00000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_8 ok_Table2_c4_15

private def t_Table2_c4_17 : NatCert :=
  (.leaf [0x5f43020d476503404c02610951035e185a03])

private theorem ok_Table2_c4_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c40210890000000001002200 6 t_Table2_c4_17 = true := by
  decide

private def t_Table2_c4_18 : NatCert :=
  (.leaf [0x5f43020d476503610951035e18023626023e01])

private theorem ok_Table2_c4_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c00200884040004001002200 6 t_Table2_c4_18 = true := by
  decide

private def t_Table2_c4_19 : NatCert :=
  (.leaf [0x435f020d4765036201610951031a0e024c4002])

private theorem ok_Table2_c4_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26800210890000000004006200 6 t_Table2_c4_19 = true := by
  decide

private def t_Table2_c4_20 : NatCert :=
  (.leaf [0x5f010d476503434402262c026109510354361803])

private theorem ok_Table2_c4_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22801200980040104001002200 6 t_Table2_c4_20 = true := by
  decide

private def t_Table2_c4_21 : NatCert :=
  (.leaf [0x261a6214040e36322c0418405e4c045f4302470d650361095103, 0x3e44544a04])

private theorem ok_Table2_c4_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26c01214994044104005106200 7 t_Table2_c4_21 = true := by
  decide

private def t_Table2_c4_22 : NatCert :=
  .branch 92 t_Table2_c4_20 t_Table2_c4_21

private theorem ok_Table2_c4_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d01214994044104005106200 7 t_Table2_c4_22 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22801200994044104005106200)
    (m2 := 0x22801200980040104005106200)
    (m3 := 0x22801200980040104001002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_20 ok_Table2_c4_21

private def t_Table2_c4_23 : NatCert :=
  .branch 90 t_Table2_c4_19 t_Table2_c4_22

private theorem ok_Table2_c4_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d41214994044104005106200 7 t_Table2_c4_23 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26800210994044104005106200)
    (m2 := 0x26800210890000000005106200)
    (m3 := 0x26800210890000000004006200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_19 ok_Table2_c4_22

private def t_Table2_c4_24 : NatCert :=
  .branch 86 t_Table2_c4_18 t_Table2_c4_23

private theorem ok_Table2_c4_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d45214994044104005106200 7 t_Table2_c4_24 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c00200894044104005106200)
    (m2 := 0x22c00200884040004005106200)
    (m3 := 0x22c00200884040004001002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_18 ok_Table2_c4_23

private def t_Table2_c4_25 : NatCert :=
  .branch 56 t_Table2_c4_17 t_Table2_c4_24

private theorem ok_Table2_c4_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d45214994144104005106200 7 t_Table2_c4_25 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d45210890000000005106200)
    (m2 := 0x22c40210890000000001002200)
    (m3 := 0x22c40210890000000001002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_17 ok_Table2_c4_24

private def t_Table2_c4_26 : NatCert :=
  (.leaf [0x205a02271b094f04150f036704185e404c04650d5f1704433d4703, 0x51556103])

private theorem ok_Table2_c4_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c42290892000008109a0a208 7 t_Table2_c4_26 = true := by
  decide

private def t_Table2_c4_27 : NatCert :=
  (.leaf [0x0f67025f01650d47031801362c02544402])

private theorem ok_Table2_c4_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa080100090004010000100a000 6 t_Table2_c4_27 = true := by
  decide

private def t_Table2_c4_28 : NatCert :=
  (.leaf [0x1551670304554f0d5f0437653d47044344021718025436262c04, 0x610f091b04])

private theorem ok_Table2_c4_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa28032809820c0104009a0a208 7 t_Table2_c4_28 = true := by
  decide

private def t_Table2_c4_29 : NatCert :=
  .branch 39 t_Table2_c4_27 t_Table2_c4_28

private theorem ok_Table2_c4_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa28032809820c010c009a0a208 7 t_Table2_c4_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa280328098204010000100a208)
    (m2 := 0xa280100090004010000100a000)
    (m3 := 0xa080100090004010000100a000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_27 ok_Table2_c4_28

private def t_Table2_c4_30 : NatCert :=
  (.leaf [0x204a223e04362c0e32041a2644620440185e4c04555f6103370d654704, 0x54565a03])

private theorem ok_Table2_c4_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26c470149140c4104505006000 7 t_Table2_c4_30 = true := by
  decide

private def t_Table2_c4_31 : NatCert :=
  (.leaf [0x44014a22023e62140309013d47021701])

private theorem ok_Table2_c4_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4000004906000000400900200 6 t_Table2_c4_31 = true := by
  decide

private def t_Table2_c4_32 : NatCert :=
  (.leaf [0x3e5a321404261a446204202c4a0e0422404c5e0418170209013d4702])

private theorem ok_Table2_c4_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4440014916004104505904200 7 t_Table2_c4_32 = true := by
  decide

private def t_Table2_c4_33 : NatCert :=
  .branch 54 t_Table2_c4_31 t_Table2_c4_32

private theorem ok_Table2_c4_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4440014916044104505904200 7 t_Table2_c4_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4440014906000000505904200)
    (m2 := 0x4000004906000000400900200)
    (m3 := 0x4000004906000000400900200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_31 ok_Table2_c4_32

private def t_Table2_c4_34 : NatCert :=
  (.leaf [0x613d430309274f1b040f510367045f170237650d4704185e02404c5603])

private theorem ok_Table2_c4_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c0429089208000800980a208 7 t_Table2_c4_34 = true := by
  decide

private def t_Table2_c4_35 : NatCert :=
  (.leaf [0x3e012726021b61094f0436185e03510f0367040d655f17043d43374704])

private theorem ok_Table2_c4_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c002808860c000c00980a208 7 t_Table2_c4_35 = true := by
  decide

private def t_Table2_c4_36 : NatCert :=
  (.leaf [0x272602611b094f040e0136185e4c040f510367040d655f170437434703])

private theorem ok_Table2_c4_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa2c002908800c000c00980e208 7 t_Table2_c4_36 = true := by
  decide

private def t_Table2_c4_37 : NatCert :=
  (.leaf [0x0e1a362c04544a44030301265a32140422405e4c041817020d4702])

private theorem ok_Table2_c4_37 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x441014910044104405906008 7 t_Table2_c4_37 = true := by
  decide

private def t_Table2_c4_38 : NatCert :=
  (.leaf [0x3d0f036704094f271b045147020d65175f044344026214024a2202])

private theorem ok_Table2_c4_38 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa480028498200000840890a208 7 t_Table2_c4_38 = true := by
  decide

private def t_Table2_c4_39 : NatCert :=
  (.leaf [0x4a014327091b042c32024f0d5f03510f036704373d65470426446203])

private theorem ok_Table2_c4_39 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa480028498208410c00800a208 7 t_Table2_c4_39 = true := by
  decide

private def t_Table2_c4_40 : NatCert :=
  (.leaf [0x0e1432030d655f1704510f0367045e4c224004373d434704261a446204, 0x271b094f045a4a2c5404])

private theorem ok_Table2_c4_40 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c4129499208410c40c90e208 8 t_Table2_c4_40 = true := by
  decide

private def t_Table2_c4_41 : NatCert :=
  .branch 24 t_Table2_c4_39 t_Table2_c4_40

private theorem ok_Table2_c4_41 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c4129499208410c40d90e208 8 t_Table2_c4_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4c4129499208410c00800a208)
    (m2 := 0xa4c4128498208410c00800a208)
    (m3 := 0xa480028498208410c00800a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_39 ok_Table2_c4_40

private def t_Table2_c4_42 : NatCert :=
  .branch 54 t_Table2_c4_38 t_Table2_c4_41

private theorem ok_Table2_c4_42 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa4c412949920c410c40d90e208 8 t_Table2_c4_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa4c4129498200000840d90e208)
    (m2 := 0xa480028498200000840890a208)
    (m3 := 0xa480028498200000840890a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_38 ok_Table2_c4_41

private def t_Table2_c4_43 : NatCert :=
  .branch 97 t_Table2_c4_37 t_Table2_c4_42

private theorem ok_Table2_c4_43 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c412949920c410c40d90e208 8 t_Table2_c4_43 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x4410149920c410c40d90e208)
    (m2 := 0x44101491004410c40d90e208)
    (m3 := 0x441014910044104405906008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_37 ok_Table2_c4_42

private def t_Table2_c4_44 : NatCert :=
  .branch 62 t_Table2_c4_36 t_Table2_c4_43

private theorem ok_Table2_c4_44 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c412949960c410c40d90e208 8 t_Table2_c4_44 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6c412908800c000c40d90e208)
    (m2 := 0xa2c002908800c000c00980e208)
    (m3 := 0xa2c002908800c000c00980e208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_36 ok_Table2_c4_43

private def t_Table2_c4_45 : NatCert :=
  .branch 86 t_Table2_c4_35 t_Table2_c4_44

private theorem ok_Table2_c4_45 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c452949960c410c40d90e208 8 t_Table2_c4_45 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2c002808960c410c40d90e208)
    (m2 := 0xa2c002808860c000c00d90e208)
    (m3 := 0xa2c002808860c000c00980a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_35 ok_Table2_c4_44

private def t_Table2_c4_46 : NatCert :=
  .branch 32 t_Table2_c4_34 t_Table2_c4_45

private theorem ok_Table2_c4_46 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c452949960c410c50d90e208 8 t_Table2_c4_46 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6c452949960c000800980a208)
    (m2 := 0xa6c4429089208000800980a208)
    (m3 := 0xa2c0429089208000800980a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_34 ok_Table2_c4_45

private def t_Table2_c4_47 : NatCert :=
  .branch 85 t_Table2_c4_33 t_Table2_c4_46

private theorem ok_Table2_c4_47 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c472949960c410c50d90e208 8 t_Table2_c4_47 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x44400149160c410c50d90e208)
    (m2 := 0x444001491604410450d90e208)
    (m3 := 0x4440014916044104505904200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_33 ok_Table2_c4_46

private def t_Table2_c4_48 : NatCert :=
  .branch 21 t_Table2_c4_30 t_Table2_c4_47

private theorem ok_Table2_c4_48 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6c472949960c410c50db0e208 8 t_Table2_c4_48 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6c472949960c4104505006000)
    (m2 := 0xa6c472949140c4104505006000)
    (m3 := 0x26c470149140c4104505006000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_30 ok_Table2_c4_47

private def t_Table2_c4_49 : NatCert :=
  .branch 92 t_Table2_c4_29 t_Table2_c4_48

private theorem ok_Table2_c4_49 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d472949960c410c50db0e208 8 t_Table2_c4_49 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa28032809960c410c50db0e208)
    (m2 := 0xa28032809820c010c50db0e208)
    (m3 := 0xa28032809820c010c009a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_29 ok_Table2_c4_48

private def t_Table2_c4_50 : NatCert :=
  .branch 56 t_Table2_c4_26 t_Table2_c4_49

private theorem ok_Table2_c4_50 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d472949961c410c50db0e208 8 t_Table2_c4_50 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d4729089200000850db0e208)
    (m2 := 0xa2c42290892000008109a0a208)
    (m3 := 0xa2c42290892000008109a0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_26 ok_Table2_c4_49

private def t_Table2_c4_51 : NatCert :=
  .branch 33 t_Table2_c4_25 t_Table2_c4_50

private theorem ok_Table2_c4_51 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d472949961c410c70db0e208 8 t_Table2_c4_51 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d472949961c4104005106208)
    (m2 := 0xa6d45214994144104005106200)
    (m3 := 0x26d45214994144104005106200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_25 ok_Table2_c4_50

private def t_Table2_c4_52 : NatCert :=
  .branch 8 t_Table2_c4_16 t_Table2_c4_51

private theorem ok_Table2_c4_52 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d472949961c410c70db0e308 8 t_Table2_c4_52 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d472949961c410c708a0a008)
    (m2 := 0xa6d47294996180008708a0a008)
    (m3 := 0xa6d03290896180008708a0a008) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_16 ok_Table2_c4_51

private def t_Table2_c4_53 : NatCert :=
  .branch 73 t_Table2_c4_7 t_Table2_c4_52

private theorem ok_Table2_c4_53 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d472969961c410c70db0e308 8 t_Table2_c4_53 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa6d4521011414410c70db0e308)
    (m2 := 0x654521011414410c50590e308)
    (m3 := 0x654521011414410c505904300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_7 ok_Table2_c4_52

private def t_Table2_c4_54 : NatCert :=
  .branch 80 t_Table2_c4_4 t_Table2_c4_53

private theorem ok_Table2_c4_54 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d473969961c410c70db0e308 8 t_Table2_c4_54 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0xa2c020028821c410c70db0e308)
    (m2 := 0xa2c020028821c000830db0e308)
    (m3 := 0xa2c020028821c000830da0a208) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c4_4 ok_Table2_c4_53

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_4`. -/
theorem Table2_104_chunk_4 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xa6d473969961c410c70db0e308 8 c = true :=
  ⟨t_Table2_c4_54, ok_Table2_c4_54⟩

private def t_Table2_c5_0 : NatCert :=
  (.leaf [0x5056444a044359074d043e5c14620447130d6504615109033b29573904, 0x41535f1904])

private theorem ok_Table2_c5_0 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2692cb249a4a00020002182280 7 t_Table2_c5_0 = true := by
  decide

private def t_Table2_c5_1 : NatCert :=
  (.leaf [0x57013b5965035e3002393802])

private theorem ok_Table2_c5_1 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20428000000b01000000000000 6 t_Table2_c5_1 = true := by
  decide

private def t_Table2_c5_2 : NatCert :=
  (.leaf [0x61090218015e30024353021a3802])

private theorem ok_Table2_c5_2 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2400800080101000005000200 6 t_Table2_c5_2 = true := by
  decide

private def t_Table2_c5_3 : NatCert :=
  (.leaf [0x0943024d57026113650330015e18021a3802])

private theorem ok_Table2_c5_3 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22408020080101000005080200 6 t_Table2_c5_3 = true := by
  decide

private def t_Table2_c5_4 : NatCert :=
  (.leaf [0x305e02181a0238390209615703290d6513040759435f044d53474104])

private theorem ok_Table2_c5_4 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c288208a0301020005082280 7 t_Table2_c5_4 = true := by
  decide

private def t_Table2_c5_5 : NatCert :=
  .branch 53 t_Table2_c5_3 t_Table2_c5_4

private theorem ok_Table2_c5_5 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c288208a0321020005082280 7 t_Table2_c5_5 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c28820080101000005082280)
    (m2 := 0x22408020080101000005080200)
    (m3 := 0x22408020080101000005080200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_3 ok_Table2_c5_4

private def t_Table2_c5_6 : NatCert :=
  .branch 59 t_Table2_c5_2 t_Table2_c5_5

private theorem ok_Table2_c5_6 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c288208a0b21020005082280 7 t_Table2_c5_6 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c28800080101000005082280)
    (m2 := 0x2400800080101000005000200)
    (m3 := 0x2400800080101000005000200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_2 ok_Table2_c5_5

private def t_Table2_c5_7 : NatCert :=
  .branch 25 t_Table2_c5_1 t_Table2_c5_6

private theorem ok_Table2_c5_7 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c288208a0b21020007082280 7 t_Table2_c5_7 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c288208a0b21000000000000)
    (m2 := 0x22c28800000b01000000000000)
    (m3 := 0x20428000000b01000000000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_1 ok_Table2_c5_6

private def t_Table2_c5_8 : NatCert :=
  (.leaf [0x41473b35040d132965045f075943045751096104185e404c0430085a03, 0x194d5303])

private theorem ok_Table2_c5_8 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c68a308b0821020003082380 7 t_Table2_c5_8 = true := by
  decide

private def t_Table2_c5_9 : NatCert :=
  (.leaf [0x59650251013b39025e013026023e01])

private theorem ok_Table2_c5_9 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20420200004a01004000000000 6 t_Table2_c5_9 = true := by
  decide

private def t_Table2_c5_10 : NatCert :=
  (.leaf [0x6109024353025e18023026023e01])

private theorem ok_Table2_c5_10 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2400800084001004001000200 6 t_Table2_c5_10 = true := by
  decide

private def t_Table2_c5_11 : NatCert :=
  (.leaf [0x3929026109025e180230260259013e01])

private theorem ok_Table2_c5_11 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x2420000004201024001000200 6 t_Table2_c5_11 = true := by
  decide

private def t_Table2_c5_12 : NatCert :=
  (.leaf [0x0d65026109023539025e18023026023e01])

private theorem ok_Table2_c5_12 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22400000004221004001002200 6 t_Table2_c5_12 = true := by
  decide

private def t_Table2_c5_13 : NatCert :=
  (.leaf [0x0d091307045f595365044729513504614339035e18023026023e01])

private theorem ok_Table2_c5_13 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c20a00884221024001082280 7 t_Table2_c5_13 = true := by
  decide

private def t_Table2_c5_14 : NatCert :=
  .branch 77 t_Table2_c5_12 t_Table2_c5_13

private theorem ok_Table2_c5_14 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c20a20884221024001082280 7 t_Table2_c5_14 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22400000004221024001082280)
    (m2 := 0x22400000004221004001082280)
    (m3 := 0x22400000004221004001002200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_12 ok_Table2_c5_13

private def t_Table2_c5_15 : NatCert :=
  .branch 65 t_Table2_c5_11 t_Table2_c5_14

private theorem ok_Table2_c5_15 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c20a208a4221024001082280 7 t_Table2_c5_15 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c20000004201024001082280)
    (m2 := 0x2420000004201024001000280)
    (m3 := 0x2420000004201024001000200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_11 ok_Table2_c5_14

private def t_Table2_c5_16 : NatCert :=
  .branch 59 t_Table2_c5_10 t_Table2_c5_15

private theorem ok_Table2_c5_16 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c20a208a4a21024001082280 7 t_Table2_c5_16 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c20a00084001004001082280)
    (m2 := 0x2400800084001004001000200)
    (m3 := 0x2400800084001004001000200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_10 ok_Table2_c5_15

private def t_Table2_c5_17 : NatCert :=
  .branch 25 t_Table2_c5_9 t_Table2_c5_16

private theorem ok_Table2_c5_17 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x22c20a208a4a21024003082280 7 t_Table2_c5_17 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c20a208a4a21004000000000)
    (m2 := 0x22c20a00004a01004000000000)
    (m3 := 0x20420200004a01004000000000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_9 ok_Table2_c5_16

private def t_Table2_c5_18 : NatCert :=
  (.leaf [0x0832143004442662031a542c0e0418405e4c0461090219435303, 0x5a3e5c4a04])

private theorem ok_Table2_c5_18 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6541814194005104007104300 7 t_Table2_c5_18 = true := by
  decide

private def t_Table2_c5_19 : NatCert :=
  (.leaf [0x5a5c0214323026041a3e624404084a2c0e0440185e4c0413090703613902])

private theorem ok_Table2_c5_19 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x6540014114205104005184380 7 t_Table2_c5_19 = true := by
  decide

private def t_Table2_c5_20 : NatCert :=
  (.leaf [0x5c5e4c62045f350d19043e54024d29575104471359650440410261433903])

private theorem ok_Table2_c5_20 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d292308b4220020002082000 7 t_Table2_c5_20 = true := by
  decide

private def t_Table2_c5_21 : NatCert :=
  (.leaf [0x1a0e5c14040d35472904543e4a4404595a023226302c0440185e4c04, 0x4d074103])

private theorem ok_Table2_c5_21 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x561034934025124005106080 7 t_Table2_c5_21 = true := by
  decide

private def t_Table2_c5_22 : NatCert :=
  (.leaf [0x3e44544a045c1a1462042630322c044c5e4018045a59024339024d575103])

private theorem ok_Table2_c5_22 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4569234194205104005100000 7 t_Table2_c5_22 = true := by
  decide

private def t_Table2_c5_23 : NatCert :=
  (.leaf [0x414d4307044759136504575109035f5e02293539034c404a035a3202])

private theorem ok_Table2_c5_23 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c682348b0224020000080280 7 t_Table2_c5_23 = true := by
  decide

private def t_Table2_c5_24 : NatCert :=
  (.leaf [0x543e444a045a5902262c32300414180e035c4c5e62040901293902])

private theorem ok_Table2_c5_24 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x4561014104205124001104200 7 t_Table2_c5_24 = true := by
  decide

private def t_Table2_c5_25 : NatCert :=
  (.leaf [0x434402195f074d044a542c034c5e4003575109035947650329353903])

private theorem ok_Table2_c5_25 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x20c29234990220120002000280 7 t_Table2_c5_25 = true := by
  decide

private def t_Table2_c5_26 : NatCert :=
  (.leaf [0x5a542630044a3e4440045c5e4c6204322c0e033901575102596502])

private theorem ok_Table2_c5_26 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24569214114205104000004000 7 t_Table2_c5_26 = true := by
  decide

private def t_Table2_c5_27 : NatCert :=
  (.leaf [0x5f43074d0440010e014c6202575109034713650329353903])

private theorem ok_Table2_c5_27 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24808230890220020000084280 7 t_Table2_c5_27 = true := by
  decide

private def t_Table2_c5_28 : NatCert :=
  (.leaf [0x262c32300454180e034c5c5e620457510903594713650429353903, 0x443e404a045f43074d04])

private theorem ok_Table2_c5_28 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d29234994225124001084280 8 t_Table2_c5_28 = true := by
  decide

private def t_Table2_c5_29 : NatCert :=
  .branch 90 t_Table2_c5_27 t_Table2_c5_28

private theorem ok_Table2_c5_29 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d69234994225124001084280 8 t_Table2_c5_29 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24808230994225124001084280)
    (m2 := 0x24808230890220020001084280)
    (m3 := 0x24808230890220020000084280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_27 ok_Table2_c5_28

private def t_Table2_c5_30 : NatCert :=
  .branch 25 t_Table2_c5_26 t_Table2_c5_29

private theorem ok_Table2_c5_30 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d69234994225124003084280 8 t_Table2_c5_30 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d69234994225104000004000)
    (m2 := 0x24d69214114205104000004000)
    (m3 := 0x24569214114205104000004000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_26 ok_Table2_c5_29

private def t_Table2_c5_31 : NatCert :=
  .branch 20 t_Table2_c5_25 t_Table2_c5_30

private theorem ok_Table2_c5_31 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d69234994225124003184280 8 t_Table2_c5_31 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d69234994225120002000280)
    (m2 := 0x24d69234990220120002000280)
    (m3 := 0x20c29234990220120002000280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_25 ok_Table2_c5_30

private def t_Table2_c5_32 : NatCert :=
  .branch 65 t_Table2_c5_24 t_Table2_c5_31

private theorem ok_Table2_c5_32 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d692349b4225124003184280 8 t_Table2_c5_32 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d69014104205124003184280)
    (m2 := 0x4561014104205124001104280)
    (m3 := 0x4561014104205124001104200) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_24 ok_Table2_c5_31

private def t_Table2_c5_33 : NatCert :=
  .branch 26 t_Table2_c5_23 t_Table2_c5_32

private theorem ok_Table2_c5_33 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d692349b4225124007184280 8 t_Table2_c5_33 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d692349b4225020000080280)
    (m2 := 0x24d692348b0224020000080280)
    (m3 := 0x20c682348b0224020000080280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_23 ok_Table2_c5_32

private def t_Table2_c5_34 : NatCert :=
  .branch 13 t_Table2_c5_22 t_Table2_c5_33

private theorem ok_Table2_c5_34 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x24d692349b4225124007186280 8 t_Table2_c5_34 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x24d692349b4225124005100000)
    (m2 := 0x24d69234994205104005100000)
    (m3 := 0x4569234194205104005100000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_22 ok_Table2_c5_33

private def t_Table2_c5_35 : NatCert :=
  .branch 97 t_Table2_c5_21 t_Table2_c5_34

private theorem ok_Table2_c5_35 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d692349b4225124007186280 8 t_Table2_c5_35 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x5610349b4225124007186280)
    (m2 := 0x561034934025124007186280)
    (m3 := 0x561034934025124005106080) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_21 ok_Table2_c5_34

private def t_Table2_c5_36 : NatCert :=
  .branch 8 t_Table2_c5_20 t_Table2_c5_35

private theorem ok_Table2_c5_36 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d692349b4225124007186380 8 t_Table2_c5_36 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d692349b4225124002082000)
    (m2 := 0x26d692349b4220020002082000)
    (m3 := 0x26d292308b4220020002082000) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_20 ok_Table2_c5_35

private def t_Table2_c5_37 : NatCert :=
  .branch 83 t_Table2_c5_19 t_Table2_c5_36

private theorem ok_Table2_c5_37 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d69a349b4225124007186380 8 t_Table2_c5_37 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x6540014114225124007186380)
    (m2 := 0x6540014114205104007186380)
    (m3 := 0x6540014114205104005184380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_19 ok_Table2_c5_36

private def t_Table2_c5_38 : NatCert :=
  .branch 59 t_Table2_c5_18 t_Table2_c5_37

private theorem ok_Table2_c5_38 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d69a349b4a25124007186380 8 t_Table2_c5_38 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d69a14194005104007186380)
    (m2 := 0x6541814194005104007104300)
    (m3 := 0x6541814194005104007104300) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_18 ok_Table2_c5_37

private def t_Table2_c5_39 : NatCert :=
  .branch 86 t_Table2_c5_17 t_Table2_c5_38

private theorem ok_Table2_c5_39 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d6da349b4a25124007186380 8 t_Table2_c5_39 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c20a208b4a25124007186380)
    (m2 := 0x22c20a208a4a21024007186380)
    (m3 := 0x22c20a208a4a21024003082280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_17 ok_Table2_c5_38

private def t_Table2_c5_40 : NatCert :=
  .branch 56 t_Table2_c5_8 t_Table2_c5_39

private theorem ok_Table2_c5_40 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d6da349b4b25124007186380 8 t_Table2_c5_40 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d6da308b0821020007186380)
    (m2 := 0x22c68a308b0821020003082380)
    (m3 := 0x22c68a308b0821020003082380) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_8 ok_Table2_c5_39

private def t_Table2_c5_41 : NatCert :=
  .branch 80 t_Table2_c5_7 t_Table2_c5_40

private theorem ok_Table2_c5_41 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d6db349b4b25124007186380 8 t_Table2_c5_41 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x22c288208a0b25124007186380)
    (m2 := 0x22c288208a0b21020007186380)
    (m3 := 0x22c288208a0b21020007082280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_7 ok_Table2_c5_40

private def t_Table2_c5_42 : NatCert :=
  .branch 54 t_Table2_c5_0 t_Table2_c5_41

private theorem ok_Table2_c5_42 :
    checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d6db349b4b65124007186380 8 t_Table2_c5_42 = true :=
  checkNatCert_pm1_branch_cand (m1 := 0x26d6db349a4a00020007186380)
    (m2 := 0x2692cb249a4a00020002182280)
    (m3 := 0x2692cb249a4a00020002182280) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ok_Table2_c5_0 ok_Table2_c5_41

/-- Verified branch-and-bound certificate chunk `Table2_104_chunk_5`. -/
theorem Table2_104_chunk_5 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0x26d6db349b4b65124007186380 8 c = true :=
  ⟨t_Table2_c5_42, ok_Table2_c5_42⟩

end ForbiddenDifferences
