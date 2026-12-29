/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x5 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x5CutsT0` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT0 : List Nat := [505280]
/-- Ordered certificate data `quadCut1r1x5CutsT1` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT1 : List Nat :=
  [2559424, 1641921, 2690080, 2690144, 3738721, 2690496, 604608, 2690499, 3608001, 2559008,
    303556, 2400707, 604618, 5342400, 433606, 1183168, 269697, 1318278, 2630947, 1345988, 5508545,
    461920, 5704801]
/-- Ordered certificate data `quadCut1r1x5CutsT2` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT2 : List Nat :=
  [2692544, 3778592, 497088, 1686977, 1352034, 641409, 1653121, 1685889, 3751297, 3314112, 431654,
    2363840, 4729257, 2433477]
/-- Ordered certificate data `quadCut1r1x5CutsT3` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT3 : List Nat :=
  [2566560, 99778, 300130, 3448002, 2397379, 633024, 4424232, 2425218, 301474]
/-- Ordered certificate data `quadCut1r1x5CutsT4` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT4 : List Nat := [606561]
/-- Ordered certificate data `quadCut1r1x5CutsT5` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT5 : List Nat :=
  [2596193, 2565152, 1653088, 597345, 1384899, 506144, 1685792, 1686816, 4629996, 3376481,
    2360673, 2400614, 3751200, 531973]
/-- Ordered certificate data `quadCut1r1x5CutsT6` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT6 : List Nat :=
  [2726241, 1546592, 3643424, 3643456, 2594881, 2595169, 638305, 2595170, 3774816, 3774496,
    336228, 2433378, 638312, 5871680, 628801, 5511520, 529765, 5443745, 1246561, 267552, 1316133,
    2533762, 1376612]
/-- Ordered certificate data `quadCut1r1x5CutsT7` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT7 : List Nat :=
  [201059, 2729441, 468129, 331235, 2394403, 334946, 4360714, 2432162, 3478691]
/-- Ordered certificate data `quadCut1r1x5CutsT8` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT8 : List Nat :=
  [235877, 428418, 2588869, 4696261, 534822, 530595, 2670754, 233669, 1476005, 534981, 2432486,
    4720802, 4729029, 3676613, 2465254, 470502, 3681765, 3685573, 2669765, 1622213, 3713509,
    1622501, 1622502, 3713221, 2664934, 2621602, 2621634, 2621637, 534821]
/-- Ordered certificate data `quadCut1r1x5CutsT9` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT9 : List Nat :=
  [468258, 3736933, 3737061, 3753189, 4791845, 4759077]
/-- Ordered certificate data `quadCut1r1x5CutsT10` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT10 : List Nat :=
  [1382529, 1546369, 2599041, 3479940, 2590981, 2557121, 534688, 4728995, 534947, 3685536, 564419,
    2626720]
/-- Ordered certificate data `quadCut1r1x5CutsT11` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT11 : List Nat :=
  [567617, 4295209, 2534927, 3513903, 167236, 2264385, 4492768, 202287, 639361, 1609194, 564614,
    3542496, 1656357, 633385]
/-- Ordered certificate data `quadCut1r1x5CutsT12` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT12 : List Nat :=
  [167366, 2689221, 4793541, 435589, 524579, 435558, 2397605, 4620483, 4629701, 3575142, 634277,
    2463141, 2499781, 2500005, 3548582, 1487045, 2525347, 2525379, 3573957, 3748037, 2700485,
    435590, 3583398, 1487269, 1487270, 2535619, 165061, 1577446, 429250]
/-- Ordered certificate data `quadCut1r1x5CutsT13` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT13 : List Nat :=
  [1346688, 1641600, 2696320, 3444004, 2687302, 435393, 2724000, 435682, 4629698, 398498, 2530497,
    3749057]
/-- Ordered certificate data `quadCut1r1x5CutsT14` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT14 : List Nat :=
  [633219, 4593158, 3649766, 4691462, 3641766, 3641798]
/-- Ordered certificate data `quadCut1r1x5CutsT15` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT15 : List Nat :=
  [4391436, 402688, 472352, 4528545, 232973, 1448360, 398629, 3709345, 468492, 1552902, 3511821,
    2633261, 235780, 2332928]
/-- Ordered certificate data `quadCut1r1x5CutsT16` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT16 : List Nat := [426532,2529827]
/-- Ordered certificate data `quadCut1r1x5CutsT17` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT17 : List Nat :=
  [2533603, 1653056, 624903, 633920, 303490, 3617318, 2396716, 625922, 269836, 234028, 269702,
    400774, 531974, 2631907]
/-- Ordered certificate data `quadCut1r1x5CutsT18` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT18 : List Nat :=
  [1246726, 632034, 1574404, 4724004, 562471, 2397545, 5805350, 595206, 5748006, 5813542, 2593193,
    528841, 367907, 5776800, 402848]
/-- Ordered certificate data `quadCut1r1x5CutsT19` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT19 : List Nat :=
  [563584, 563595, 197026, 2595010, 3545219, 2397573, 3446252, 562697, 624098, 496041, 197165,
    2195878, 165156]
/-- Ordered certificate data `quadCut1r1x5CutsT20` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT20 : List Nat := [2625026,526852]
/-- Ordered certificate data `quadCut1r1x5CutsT21` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT21 : List Nat :=
  [1183269, 469219, 2688492, 427403, 5643653, 5679585, 567777, 365954, 4627844, 400775, 1479204,
    499013, 4731269, 5849477, 2432460]
/-- Ordered certificate data `quadCut1r1x5CutsT22` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT22 : List Nat :=
  [2630882, 1686785, 459079, 267557, 562469, 3786245, 165385, 431653, 267817, 2426377, 2532578,
    470113, 336163, 465219]
/-- Ordered certificate data `quadCut1r1x5CutsT23` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsT23 : List Nat :=
  [396577, 396745, 100835, 2690211, 591340, 463267, 100879, 2296293, 233860, 3705986, 2432294,
    3481001, 400940]

private theorem ok_t0 : validCell 18 20 moves L1 L2 5 0 quadCut1r1x5CutsT0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 5 1 quadCut1r1x5CutsT1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 5 2 quadCut1r1x5CutsT2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 5 3 quadCut1r1x5CutsT3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 5 4 quadCut1r1x5CutsT4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 5 5 quadCut1r1x5CutsT5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 5 6 quadCut1r1x5CutsT6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 5 7 quadCut1r1x5CutsT7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 5 8 quadCut1r1x5CutsT8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 5 9 quadCut1r1x5CutsT9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 5 10 quadCut1r1x5CutsT10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 5 11 quadCut1r1x5CutsT11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 5 12 quadCut1r1x5CutsT12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 5 13 quadCut1r1x5CutsT13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 5 14 quadCut1r1x5CutsT14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 5 15 quadCut1r1x5CutsT15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 5 16 quadCut1r1x5CutsT16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 5 17 quadCut1r1x5CutsT17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 5 18 quadCut1r1x5CutsT18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 5 19 quadCut1r1x5CutsT19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 5 20 quadCut1r1x5CutsT20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 5 21 quadCut1r1x5CutsT21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 5 22 quadCut1r1x5CutsT22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 5 23 quadCut1r1x5CutsT23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x5CutsR1X5` for the quad cut1r1x5 case. -/
noncomputable def quadCut1r1x5CutsR1X5 : List (List Nat) :=
  [quadCut1r1x5CutsT0, quadCut1r1x5CutsT1, quadCut1r1x5CutsT2, quadCut1r1x5CutsT3,
    quadCut1r1x5CutsT4, quadCut1r1x5CutsT5, quadCut1r1x5CutsT6, quadCut1r1x5CutsT7,
    quadCut1r1x5CutsT8, quadCut1r1x5CutsT9,
    quadCut1r1x5CutsT10, quadCut1r1x5CutsT11, quadCut1r1x5CutsT12, quadCut1r1x5CutsT13,
      quadCut1r1x5CutsT14, quadCut1r1x5CutsT15, quadCut1r1x5CutsT16, quadCut1r1x5CutsT17,
      quadCut1r1x5CutsT18,
    quadCut1r1x5CutsT19, quadCut1r1x5CutsT20, quadCut1r1x5CutsT21, quadCut1r1x5CutsT22,
      quadCut1r1x5CutsT23]

theorem cut_r1_x5 : validRepRound 18 20 moves L1 L2 5 quadCut1r1x5CutsR1X5 = true := by
  unfold validRepRound
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  have h24 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t =
    10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨
    t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases h24 with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl|
    rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl
  · exact ok_t0
  · exact ok_t1
  · exact ok_t2
  · exact ok_t3
  · exact ok_t4
  · exact ok_t5
  · exact ok_t6
  · exact ok_t7
  · exact ok_t8
  · exact ok_t9
  · exact ok_t10
  · exact ok_t11
  · exact ok_t12
  · exact ok_t13
  · exact ok_t14
  · exact ok_t15
  · exact ok_t16
  · exact ok_t17
  · exact ok_t18
  · exact ok_t19
  · exact ok_t20
  · exact ok_t21
  · exact ok_t22
  · exact ok_t23

end Sun273568.Quad.Prune1
