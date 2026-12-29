/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x1 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x1_cuts_t0` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t0 : List Nat := [3675655,529959,1741160,561344,693797]
/-- Ordered certificate data `quadCut2r1x1_cuts_t1` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t1 : List Nat :=
  [2624806, 1576133, 2624805, 3572899, 528644, 3345861, 328835, 2531717, 336352, 336356, 1577221,
    527783, 626157, 4725985, 4726177, 1678753, 639105, 2772388, 569536, 2738528, 3786144, 1690027,
    1688928, 2671015, 2737579, 2499052, 666154, 633316, 633312, 4530668, 570465, 2523233, 427105,
    558177, 671177, 1741219, 2724096, 1479179, 4630721]
/-- Ordered certificate data `quadCut2r1x1_cuts_t2` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t2 : List Nat :=
  [3446019, 591328, 2328001, 2328033, 2328046, 3835374, 2790894, 2563527, 1574374, 2870733,
    659584, 659680, 2756836, 769478, 3910054, 766406, 595436, 3446151, 435297, 498180, 299535,
    2767405, 1820106, 1352205, 4752481, 569508, 402957, 3543460, 264613, 3412493, 299533, 2494989,
    2863523, 754125, 471565, 2822661, 598437, 2568620, 604621, 772557, 3652037, 763403, 335012,
    329190, 4660676, 3912097, 2834959, 4326792, 3907016, 233960, 539046]
/-- Ordered certificate data `quadCut2r1x1_cuts_t3` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t3 : List Nat :=
  [4462055, 2659817, 4858345, 2757927, 2761191, 1316329, 2692391, 2771239, 531847, 1709410,
    1481155, 658530]
/-- Ordered certificate data `quadCut2r1x1_cuts_t4` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t4 : List Nat := [529927,3675687,724129,524806,1769930]
/-- Ordered certificate data `quadCut2r1x1_cuts_t5` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t5 : List Nat :=
  [3683650, 630177, 2738528, 2738592, 3768747, 2738603, 2621867, 2697575, 1676709, 727169, 727265,
    2824420, 2164203, 531881, 3683623, 264549, 362853, 3607013, 2431503, 1149288, 1553967,
    4820032, 363716, 3878372, 769510, 3882543, 437807, 2829871, 734767, 2460130, 690667, 2822694,
    371247, 499174, 231915, 2468329, 335339, 5843300, 3508704, 2265645, 4934985, 3737962, 739754,
    333285, 3481958, 428590, 604356, 637349, 734765, 664100, 435264]
/-- Ordered certificate data `quadCut2r1x1_cuts_t6` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t6 : List Nat :=
  [2659717, 1610949, 2659718, 726340, 3818854, 3777730, 1774918, 637058, 2598182, 506273, 506276,
    562663, 558573, 5838048, 1639904, 5838304, 164992, 2295268, 363681, 2328001, 3245537, 1279470,
    1148353, 2264551, 2196974, 4700585, 298048, 2794560, 625728, 631872, 268683, 1769954, 2819393,
    1779246, 4662432, 2600361, 465416, 460196, 460193]
/-- Ordered certificate data `quadCut2r1x1_cuts_t7` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t7 : List Nat :=
  [4734375, 2624940, 595239, 5740972, 2627975, 2595239, 1588652, 2333063, 2628999, 1579459,
    563298, 1713506]
/-- Ordered certificate data `quadCut2r1x1_cuts_t8` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t8 : List Nat :=
  [1803552, 4960580, 2855274, 690628, 5637482, 2491716, 2852196, 1814890, 2130276, 2851172,
    721952, 1681793]
/-- Ordered certificate data `quadCut2r1x1_cuts_t9` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t9 : List Nat :=
  [723204, 727368, 5933187, 5933315, 1743107, 198883, 2295047, 266434, 3346690, 2294050, 1245480,
    2230532, 1249570, 2298152, 2820454, 1771717, 2820453, 3886469, 559527, 3811489, 1608101,
    668897, 438594, 438599, 2501061, 4630723, 1616425, 2660770, 1613057, 361867, 331873, 659553,
    665697, 2697313, 4633034, 3547594, 427535, 432455, 432450]
/-- Ordered certificate data `quadCut2r1x1_cuts_t10` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t10 : List Nat :=
  [655682, 2806083, 2806147, 2760074, 3854730, 3906954, 1706310, 2794884, 558210, 558306, 3704036,
    2299272, 754122, 3914180, 365958, 3577094, 267654, 3914145, 1217004, 2393608, 571946, 668998,
    3515781, 701669, 393477, 595336, 464425, 297222, 705962, 2790828, 3449288, 4867533, 3413251,
    2198058, 2364673, 5940615, 164232, 295304, 2657829, 303656, 2662952, 266469, 536837, 3711239,
    3715624, 467496, 1520168, 571944, 4853857, 634407, 469089]
/-- Ordered certificate data `quadCut2r1x1_cuts_t11` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t11 : List Nat := [756228,3901988,761349,561346,1613225]
/-- Ordered certificate data `quadCut2r1x1_cuts_t12` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t12 : List Nat :=
  [1673601, 4557060, 2820552, 4828616, 2731268, 2722244, 1411528, 2787780, 2805188, 754020,
    1508640, 626720]
/-- Ordered certificate data `quadCut2r1x1_cuts_t13` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t13 : List Nat :=
  [694531, 2294018, 2294050, 3342632, 2693416, 3737896, 1808645, 2523428, 2769225, 625795, 625891,
    3771620, 536869, 539941, 3679557, 690536, 3475812, 3475936, 331272, 394759, 469056, 1786281,
    2733610, 301317, 3584294, 535052, 295142, 699718, 531785, 767301, 3685698, 2868744, 4620583,
    2657798, 2637120, 701769, 704841, 3650922, 98792, 2621929, 4394475, 2592266, 505354, 3640647,
    331274, 3509770, 1419786, 502282, 736486, 365894, 4921408]
/-- Ordered certificate data `quadCut2r1x1_cuts_t14` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t14 : List Nat :=
  [758084, 659784, 4948098, 1704258, 4948290, 774370, 2772295, 736419, 3887427, 2806147, 1757578,
    2873668, 1790339, 2838922, 2855365, 1806533, 2855366, 3610816, 3278118, 757223, 301280,
    369923, 369927, 2567526, 1805798, 3648872, 664835, 664839, 632365, 1510924, 4662434, 735296,
    2563136, 4564328, 1641792, 2756067, 464960, 727104, 635337]
/-- Ordered certificate data `quadCut2r1x1_cuts_t15` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t15 : List Nat := [3901956,756260,1641964,592422,724131]
/-- Ordered certificate data `quadCut2r1x1_cuts_t16` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t16 : List Nat :=
  [2397408, 775660, 2527776, 436768, 4629953, 337440, 4630049, 4628906, 4531265, 3549601, 335301,
    371045, 337345, 1582535, 231782, 1345792]
/-- Ordered certificate data `quadCut2r1x1_cuts_t17` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t17 : List Nat :=
  [1575301, 1804714, 2460108, 2565409, 4728097, 2592071, 3474944, 4523392, 3245580, 3474956,
    460301, 1740290, 2837699, 633027, 2730469, 502319, 2730181, 2329030, 3313159, 495111, 757255,
    497159, 2854439, 661006, 2871822, 757294, 696806, 494022, 499142, 3442881, 1215815, 1216010,
    1381888, 1543690]
/-- Ordered certificate data `quadCut2r1x1_cuts_t18` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t18 : List Nat :=
  [1807718, 1578410, 2364777, 2533826, 4958658, 432650, 3346955, 3447307, 1643009, 2494884,
    3447299, 4495715, 398629, 2261285, 393509, 601349, 625161, 2736649, 528937, 3279364, 528900,
    2626084, 395780, 397828, 2761990, 402984, 3810501, 664736, 2770080, 3478690, 1346051, 1182116,
    1182221, 1446413]
/-- Ordered certificate data `quadCut2r1x1_cuts_t19` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t19 : List Nat :=
  [2427011, 606568, 468515, 3646786, 4664746, 5579841, 4663586, 4663842, 337443, 2559523, 1381859,
    1812772, 337186, 295206, 303494, 164229]
/-- Ordered certificate data `quadCut2r1x1_cuts_t20` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t20 : List Nat :=
  [2634977, 65961, 2827777, 604518, 472416, 471494, 1480039, 772549, 1815873, 468481, 5678432,
    5678592, 472577, 4666464, 5744104, 3616224]
/-- Ordered certificate data `quadCut2r1x1_cuts_t21` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t21 : List Nat :=
  [1575365, 1578472, 2637260, 2565475, 4655459, 535942, 3684547, 699782, 2802054, 437770, 2829796,
    732708, 765476, 3922468, 1781295, 1816098, 1825252, 1825327, 5912002, 3814946, 3814958,
    3887662, 665128, 1777184, 400710, 755244, 2262572, 2529605, 2529477, 432321, 2297025, 726540,
    2823684, 726564]
/-- Ordered certificate data `quadCut2r1x1_cuts_t22` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t22 : List Nat :=
  [1807654, 1804776, 2863465, 2533760, 4625792, 467469, 2869605, 3912864, 598373, 762213, 2662663,
    1622279, 3719719, 1622568, 1587745, 533031, 565799, 1614376, 3783201, 5880097, 3783209,
    3786281, 633391, 1606179, 2229410, 459938, 2557350, 3605701, 559627, 2656775, 559655, 2296363,
    530987, 491941]
/-- Ordered certificate data `quadCut2r1x1_cuts_t23` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_t23 : List Nat :=
  [2865282, 234954, 1587618, 1509764, 704806, 472451, 505125, 701829, 2664962, 436738, 3580163,
    5715040, 5646824, 472578, 5712387, 5712259]

private theorem ok_t0 : validCell 18 24 moves L1 L2 1 0 quadCut2r1x1_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 1 1 quadCut2r1x1_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 1 2 quadCut2r1x1_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 1 3 quadCut2r1x1_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 1 4 quadCut2r1x1_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 1 5 quadCut2r1x1_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 1 6 quadCut2r1x1_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 1 7 quadCut2r1x1_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 1 8 quadCut2r1x1_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 1 9 quadCut2r1x1_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 1 10 quadCut2r1x1_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 1 11 quadCut2r1x1_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 1 12 quadCut2r1x1_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 1 13 quadCut2r1x1_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 1 14 quadCut2r1x1_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 1 15 quadCut2r1x1_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 1 16 quadCut2r1x1_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 1 17 quadCut2r1x1_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 1 18 quadCut2r1x1_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 1 19 quadCut2r1x1_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 1 20 quadCut2r1x1_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 1 21 quadCut2r1x1_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 1 22 quadCut2r1x1_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 1 23 quadCut2r1x1_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x1_cuts_r1_x1` for the quad cut2r1x1 case. -/
noncomputable def quadCut2r1x1_cuts_r1_x1 : List (List Nat) :=
  [quadCut2r1x1_cuts_t0, quadCut2r1x1_cuts_t1, quadCut2r1x1_cuts_t2, quadCut2r1x1_cuts_t3,
    quadCut2r1x1_cuts_t4, quadCut2r1x1_cuts_t5, quadCut2r1x1_cuts_t6, quadCut2r1x1_cuts_t7,
    quadCut2r1x1_cuts_t8, quadCut2r1x1_cuts_t9,
    quadCut2r1x1_cuts_t10, quadCut2r1x1_cuts_t11, quadCut2r1x1_cuts_t12, quadCut2r1x1_cuts_t13,
      quadCut2r1x1_cuts_t14, quadCut2r1x1_cuts_t15, quadCut2r1x1_cuts_t16, quadCut2r1x1_cuts_t17,
      quadCut2r1x1_cuts_t18,
    quadCut2r1x1_cuts_t19, quadCut2r1x1_cuts_t20, quadCut2r1x1_cuts_t21, quadCut2r1x1_cuts_t22,
      quadCut2r1x1_cuts_t23]

theorem cut_r1_x1 : validRepRound 18 24 moves L1 L2 1 quadCut2r1x1_cuts_r1_x1 = true := by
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
