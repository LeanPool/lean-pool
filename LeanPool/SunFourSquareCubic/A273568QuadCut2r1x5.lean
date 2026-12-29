/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x5 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x5_cuts_t0` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t0 : List Nat :=
  [3605635, 3278052, 2557156, 5702883, 3867779, 3881091, 3908006, 757158, 768421, 2823330, 295398]
/-- Ordered certificate data `quadCut2r1x5_cuts_t1` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t1 : List Nat :=
  [4888768, 3812417, 2753728, 2786496, 3807424, 4903104, 3807425, 3605830, 468294, 2753568,
    693443, 4554945, 2665921, 464198, 696776, 568776, 1410305, 568577, 1410310, 1755591, 4555142,
    2197536, 2754592, 1707040, 5442752, 3648774, 689345, 699585, 470402, 2568579, 1737760,
    2788711]
/-- Ordered certificate data `quadCut2r1x5_cuts_t2` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t2 : List Nat :=
  [2763808, 655840, 655841, 2294816, 661984, 762273, 4391265, 2861410, 760165, 33163, 328075,
    329099, 1448133, 760035, 764993, 3905889]
/-- Ordered certificate data `quadCut2r1x5_cuts_t3` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t3 : List Nat :=
  [539050, 464426, 573834, 573866, 2840069, 2828716, 2458150, 2839972, 2786692, 4916612, 2872740,
    1825188, 3835308, 3868076]
/-- Ordered certificate data `quadCut2r1x5_cuts_t4` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t4 : List Nat :=
  [3778690, 4827362, 2730212, 3477634, 3772546, 3886308, 2625731, 701861, 330214, 3639781, 559589]
/-- Ordered certificate data `quadCut2r1x5_cuts_t5` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t5 : List Nat :=
  [3545120, 694689, 694688, 3820576, 661921, 494048, 657634, 1715397, 5951936, 2558403, 395360,
    3803584, 657862, 637385, 702921, 708041]
/-- Ordered certificate data `quadCut2r1x5_cuts_t6` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t6 : List Nat :=
  [5898401, 3545184, 3807392, 5439649, 2719905, 2726049, 3807393, 436485, 3778821, 2725920,
    524450, 5943456, 2493792, 534789, 491882, 396650, 396608, 1683776, 1683781, 1278311, 5943589,
    2654663, 3905568, 1611808, 2868256, 5915809, 403747, 393376, 2468130, 1671200, 622752,
    3547461]
/-- Ordered certificate data `quadCut2r1x5_cuts_t7` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t7 : List Nat :=
  [333288, 535048, 2228774, 2560489, 2228708, 2720036, 4821284, 2163172, 1182180, 3768809,
    3772905, 2798085, 167208, 167400]
/-- Ordered certificate data `quadCut2r1x5_cuts_t8` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t8 : List Nat :=
  [671247, 2735235, 4869506, 2735234, 467141, 467493, 4686021, 2688161, 5898754, 2801157, 66061,
    3911183, 2567526, 5809511, 1621519, 2331810, 758946, 1809570, 2801125, 2800837, 2768358,
    3637765, 2801158, 2670053, 2801126, 1621509, 3851791, 4932805, 4689382, 167392, 503269,
    1617382, 708007, 635437, 690625]
/-- Ordered certificate data `quadCut2r1x5_cuts_t9` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t9 : List Nat :=
  [2760162, 2820224, 2820640, 3869220, 559653, 1620359, 1216937, 1676713, 3606757, 395557, 166183,
    2332103, 2265549, 3577057, 3577060, 165313, 2528711, 2530759, 166116, 2669102, 2655395,
    2669095, 1620524]
/-- Ordered certificate data `quadCut2r1x5_cuts_t10` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t10 : List Nat :=
  [3376387, 623875, 1705219, 1711363, 675075, 4597922, 637187, 460033, 2721025, 637185, 623713,
    636001, 427137, 132227, 427265, 459873, 637025, 459905, 3605635, 1514755, 2557188, 1674304,
    1677474, 2770281, 3778722, 4829248, 4829346, 3771552, 397604, 725123]
/-- Ordered certificate data `quadCut2r1x5_cuts_t11` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t11 : List Nat :=
  [2664805, 695655, 5606597, 5809537, 363018, 364037, 2458817, 558276, 4558149, 560613, 3706342,
    4754790, 4558150, 597479, 463011, 2690277, 1183013, 593383, 397605, 2330087, 663018, 232775]
/-- Ordered certificate data `quadCut2r1x5_cuts_t12` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t12 : List Nat :=
  [268845, 2360450, 4392227, 2360451, 526531, 1640643, 2703555, 2359718, 2359846, 1314349,
    2362790, 401830, 1445285, 3541549, 573857, 2359493, 2365861, 2359845, 3842598, 5939397,
    2359717, 1314342, 4328645, 3244589, 5808549, 33255, 361999, 2727104, 754016, 501957, 502278,
    775727, 4889123, 2501061, 4623815]
/-- Ordered certificate data `quadCut2r1x5_cuts_t13` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t13 : List Nat :=
  [197954, 623938, 1644866, 1677634, 3787074, 4664515, 329026, 1606753, 1705155, 329024, 2721088,
    633152, 296000, 623680, 631936, 740482, 632896, 632960, 3778690, 1648962, 2730308, 328768,
    632128, 3704001, 3605699, 5604449, 4555971, 725122, 732548, 2297292]
/-- Ordered certificate data `quadCut2r1x5_cuts_t14` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t14 : List Nat :=
  [1379623, 2855041, 2855425, 3904004, 757254, 2428427, 2723010, 2428423, 1379849, 1574380,
    1786348, 3909862, 2703719, 765318, 770439, 2834923, 770276, 3679456, 3679460, 639328, 2631015,
    2696551, 2693539]
/-- Ordered certificate data `quadCut2r1x5_cuts_t15` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t15 : List Nat :=
  [2559430, 4763845, 590279, 4623648, 766504, 5812486, 5812485, 3706277, 560550, 5803461, 2661606,
    597415, 731330, 1787270, 564647, 732550, 2704807, 596392, 607495, 2732192, 625828, 569894]
/-- Ordered certificate data `quadCut2r1x5_cuts_t16` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t16 : List Nat :=
  [1114433, 3572225, 263459, 722464, 2722212, 471461, 1581613, 371046, 168493]
/-- Ordered certificate data `quadCut2r1x5_cuts_t17` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t17 : List Nat :=
  [721952, 4925504, 2426048, 329024, 1377606, 623942, 633158, 2819616, 721984, 722466, 1779842,
    607556, 629858]
/-- Ordered certificate data `quadCut2r1x5_cuts_t18` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t18 : List Nat :=
  [2262337, 331203, 3245514, 3834149, 3680576, 2130249, 229733, 527776, 533920, 328009, 3474761,
    458916, 1281483, 98627, 739556, 2664809, 98831, 2837700, 331275, 2719940, 2818244, 2851332,
    1641995, 600587, 622948, 3640744, 3245545, 2428393, 3476768, 2666919, 572843, 403974, 328198,
    1638596, 1788100, 3245417, 533728, 2736487, 3539367, 3542441, 1552809, 3245609, 2492643,
    1312073]
/-- Ordered certificate data `quadCut2r1x5_cuts_t19` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t19 : List Nat := [1645927,462379,2865644,469318]
/-- Ordered certificate data `quadCut2r1x5_cuts_t20` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t20 : List Nat :=
  [1824000, 3843616, 638338, 627201, 2852324, 737807, 371174, 1545743, 471493]
/-- Ordered certificate data `quadCut2r1x5_cuts_t21` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t21 : List Nat :=
  [2736384, 571746, 3786088, 3609857, 3834246, 3853704, 707014, 431585, 562657, 2734472, 702856,
    698564, 1656267, 705794, 3711466, 3717505, 3845607, 1417708, 3714540, 3786252, 2461159,
    2862306, 2668972, 3786156, 3786188, 1686920, 265710, 470565, 703013, 706093, 466478, 1282212,
    2789540, 1744036, 1613358, 571950, 431329, 2262471, 689604, 233700, 2559436, 2229412, 2786468,
    2787876]
/-- Ordered certificate data `quadCut2r1x5_cuts_t22` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t22 : List Nat :=
  [626720, 4657249, 2734241, 637185, 460037, 623877, 1685765, 2724353, 626785, 627203, 1511555,
    232708, 590946]
/-- Ordered certificate data `quadCut2r1x5_cuts_t23` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_t23 : List Nat := [1646023,567822,469253,2427305]

private theorem ok_t0 : validCell 18 24 moves L1 L2 5 0 quadCut2r1x5_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 5 1 quadCut2r1x5_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 5 2 quadCut2r1x5_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 5 3 quadCut2r1x5_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 5 4 quadCut2r1x5_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 5 5 quadCut2r1x5_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 5 6 quadCut2r1x5_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 5 7 quadCut2r1x5_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 5 8 quadCut2r1x5_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 5 9 quadCut2r1x5_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 5 10 quadCut2r1x5_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 5 11 quadCut2r1x5_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 5 12 quadCut2r1x5_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 5 13 quadCut2r1x5_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 5 14 quadCut2r1x5_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 5 15 quadCut2r1x5_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 5 16 quadCut2r1x5_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 5 17 quadCut2r1x5_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 5 18 quadCut2r1x5_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 5 19 quadCut2r1x5_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 5 20 quadCut2r1x5_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 5 21 quadCut2r1x5_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 5 22 quadCut2r1x5_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 5 23 quadCut2r1x5_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x5_cuts_r1_x5` for the quad cut2r1x5 case. -/
noncomputable def quadCut2r1x5_cuts_r1_x5 : List (List Nat) :=
  [quadCut2r1x5_cuts_t0, quadCut2r1x5_cuts_t1, quadCut2r1x5_cuts_t2, quadCut2r1x5_cuts_t3,
    quadCut2r1x5_cuts_t4, quadCut2r1x5_cuts_t5, quadCut2r1x5_cuts_t6, quadCut2r1x5_cuts_t7,
    quadCut2r1x5_cuts_t8, quadCut2r1x5_cuts_t9,
    quadCut2r1x5_cuts_t10, quadCut2r1x5_cuts_t11, quadCut2r1x5_cuts_t12, quadCut2r1x5_cuts_t13,
      quadCut2r1x5_cuts_t14, quadCut2r1x5_cuts_t15, quadCut2r1x5_cuts_t16, quadCut2r1x5_cuts_t17,
      quadCut2r1x5_cuts_t18,
    quadCut2r1x5_cuts_t19, quadCut2r1x5_cuts_t20, quadCut2r1x5_cuts_t21, quadCut2r1x5_cuts_t22,
      quadCut2r1x5_cuts_t23]

theorem cut_r1_x5 : validRepRound 18 24 moves L1 L2 5 quadCut2r1x5_cuts_r1_x5 = true := by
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

end Sun273568.Quad.Prune2
