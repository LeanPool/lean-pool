/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x10 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x10_cuts_t0` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t0 : List Nat :=
  [3719692, 2631216, 1680944, 2794852, 2794948, 2794955, 471599, 3682820, 3682564, 2657800,
    2704896, 2690568, 2704904, 2868616, 607755, 1579532, 1804839, 1804679, 232643]
/-- Ordered certificate data `quadCut2r1x10_cuts_t1` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t1 : List Nat :=
  [3584557, 700972, 1216836, 563656, 432680, 4592966, 398886, 4396353, 5445162, 301217, 4593066,
    4593197, 2725424, 235715, 1250630, 232641, 330945, 167430, 1809900, 2562368, 5910592]
/-- Ordered certificate data `quadCut2r1x10_cuts_t2` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t2 : List Nat :=
  [499246, 4622883, 4688419, 505379, 2594350, 1487399, 1543657, 1543727, 1751401, 462313, 2603497,
    2603296, 2636064, 3684713, 2603488, 2636256, 2637289, 2636267, 775659, 537065, 493927,
    2497959]
/-- Ordered certificate data `quadCut2r1x10_cuts_t3` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t3 : List Nat :=
  [5741666, 4562117, 3550758, 2659782, 1611971, 2657827, 3507750, 394790, 2824389, 530858,
    1279525, 3507749, 1416741, 4565546, 3507525, 4562246, 2468389, 368166, 230954, 2459178,
    368170, 1416517, 1738282, 2797098, 3507526, 1279301, 3511622, 2491589, 394789, 2798122,
    2600427, 2600291, 364675, 1620096, 2734624, 493956, 1383973, 4529315, 1551491, 493068,
    3813901]
/-- Ordered certificate data `quadCut2r1x10_cuts_t4` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t4 : List Nat :=
  [736612, 3878148, 768549, 3246403, 1775140, 726566, 2329098, 4833829, 2727472, 3803654, 1673738,
    232970, 3769857, 2838053, 5837348, 3867809, 594245, 2691621, 3787301, 2691393, 4831395,
    235780, 700736, 759299, 398818, 1755685, 2805125, 5918213, 1718433, 1416513, 1613315, 564771,
    2661936, 2530864, 2425359, 557539, 4767247, 2654723, 1606159]
/-- Ordered certificate data `quadCut2r1x10_cuts_t5` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t5 : List Nat :=
  [4751688, 570760, 3851658, 464426, 471594, 65796, 360708, 362756, 1521197, 1282244, 3609926,
    592328, 164202, 2433383, 1452586, 557316, 771400, 361994, 2458949, 361989, 329027, 371011,
    525731, 4260299]
/-- Ordered certificate data `quadCut2r1x10_cuts_t6` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t6 : List Nat :=
  [2656708, 2197963, 66091, 395819, 724195, 724323, 3870055, 393770, 133668, 3179045, 1550882,
    2528709, 2758085, 427557, 3574318, 2602542, 2589029, 671173, 2265539, 2593227, 3670563,
    3677731, 3310117, 4359717, 65995, 3672611, 1581281, 496162, 4687394, 2818403, 2264515,
    1487404, 495043, 2526667, 429611, 429614, 2130474, 3637803, 2526563, 5805577, 1148067, 363811,
    3511625, 656776, 669130, 3313161, 1742185, 165391, 567654, 498211, 573961, 527524, 2588832,
    2769058, 607747, 526691, 759904, 458915, 754019, 5603690, 2665793, 2654531, 771400]
/-- Ordered certificate data `quadCut2r1x10_cuts_t7` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t7 : List Nat :=
  [1588644, 757824, 532994, 432522, 4958766, 2527618, 2529666, 758208, 770533, 2566497, 636164,
    2734594, 5873165, 592134, 600358, 640321, 2737610, 1787398, 570696, 565704, 267718]
/-- Ordered certificate data `quadCut2r1x10_cuts_t8` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t8 : List Nat :=
  [596224, 567683, 771456, 2566534, 1748097, 1791105, 492036, 2490885, 3712164, 3718308, 736385,
    3646628, 2669697, 1621153, 1474889, 557509, 655877, 3749193, 2669761, 572613, 492037]
/-- Ordered certificate data `quadCut2r1x10_cuts_t9` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t9 : List Nat :=
  [592162, 427554, 705964, 702887, 2753960, 656643, 2753955, 731462, 2768259, 5576001, 670851,
    755170, 767330, 565444, 776747]
/-- Ordered certificate data `quadCut2r1x10_cuts_t10` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t10 : List Nat :=
  [1737064, 2799144, 2720005, 2737413, 2720101, 2720104, 707944, 766506, 328037, 690538, 1542496,
    1722560, 534721, 573953, 2327074, 3647744, 2664608, 502240, 3713477, 2393378]
/-- Ordered certificate data `quadCut2r1x10_cuts_t11` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t11 : List Nat :=
  [365730, 601250, 2332066, 689576, 4554914, 335264, 564640, 567712, 4426050, 2459970, 3513666,
    2465194, 231783, 3516578, 3834210, 2792898, 131428, 1737060, 692580, 131620, 728448, 730500,
    2670112, 742432, 736800, 2833760, 2526628, 742529, 2395556, 496143, 664104, 3901762, 2858306,
    3910978, 1318434, 2852929, 2853185, 368162, 231906, 2327085, 1278498, 5999074, 772256]
/-- Ordered certificate data `quadCut2r1x10_cuts_t12` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t12 : List Nat :=
  [2492742, 2328905, 2497858, 362755, 3246435, 2591076, 2689578, 502116, 534020, 297252, 330246,
    1582276, 534025, 668170, 1149475, 5343651, 2163108, 2497898, 2492933, 66691, 230531, 2328707,
    2656419, 5343363, 667973, 66052, 5573125, 624769, 329889, 3509379, 2163205, 1376549, 363715,
    1689033, 3473925, 2230726, 5572768, 2656704, 2722249, 66020, 3901954, 3574081, 688611, 494053,
    66063, 5573120, 2460160, 369094]
/-- Ordered certificate data `quadCut2r1x10_cuts_t13` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t13 : List Nat :=
  [5801090, 436648, 1770626, 776610, 630083, 99813, 1609090, 564615, 2862464, 1148162, 1790082]
/-- Ordered certificate data `quadCut2r1x10_cuts_t14` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t14 : List Nat :=
  [2830499, 1487395, 438821, 3813539, 2262562, 198178, 202274, 2499747, 3649861, 435363, 722469,
    3509609, 5705060, 3902820, 1820132, 562470, 2264425, 771200, 2868704, 3912167, 761089,
    2858408, 2500997, 499050, 337285, 402821, 1415232, 3709410, 607427, 1641862]
/-- Ordered certificate data `quadCut2r1x10_cuts_t15` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t15 : List Nat :=
  [2568385, 1577251, 2855072, 2230468, 1216707, 1577155, 2558246, 2636070, 769408, 526726, 559565,
    2755074, 2820290, 2838722, 3888609, 2805217, 1676481]
/-- Ordered certificate data `quadCut2r1x10_cuts_t16` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t16 : List Nat :=
  [1803624, 394664, 2692482, 2722244, 5802437, 3737893, 3753253, 3639753, 773510, 197030, 760262,
    2465313, 565808, 369200, 568880, 360936, 3513826]
/-- Ordered certificate data `quadCut2r1x10_cuts_t17` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t17 : List Nat :=
  [557380, 525542, 762215, 2704676, 661894, 3675686, 640421, 593349]
/-- Ordered certificate data `quadCut2r1x10_cuts_t18` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t18 : List Nat :=
  [2629729, 401635, 1581283, 536803, 528868, 560649, 561679, 2658793, 494882, 540001, 496107,
    2722347, 5881985, 3770730, 2727466, 638305, 1683944, 2727464, 400712, 2637089, 3776041,
    572710, 133639, 134665, 561673, 2727274, 3776043, 2603332, 5914721, 2624035, 5882401]
/-- Ordered certificate data `quadCut2r1x10_cuts_t19` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t19 : List Nat :=
  [2230634, 5867882, 2724202, 563686, 596194, 1722663, 1612260, 732417, 738826]
/-- Ordered certificate data `quadCut2r1x10_cuts_t20` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t20 : List Nat :=
  [2263137, 3672385, 3803457, 533921, 672225, 755937, 672065, 2755050, 2769386, 2723009, 707777,
    2195649, 4817093, 2591969, 3768678, 1640929, 674113, 2591937, 2591169, 2755054, 638145,
    2731169, 2559206, 3768677, 2730181, 624737, 634977, 1705089, 2721089, 2753857, 673249,
    2597060, 494020, 1554887, 506119, 707942]
/-- Ordered certificate data `quadCut2r1x10_cuts_t21` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t21 : List Nat :=
  [2836900, 4785282, 4785570, 4392397, 2836610, 2819490, 2836898, 1081805, 3852706, 689613,
    4786594, 2787746, 4786658, 4425187, 3607944, 3513836, 673922, 3617196, 1749420, 4895115,
    3842475, 1749419, 662946, 3612076, 3841452, 2797957, 590979, 230819, 2797925, 1749413,
    2563496, 4902277, 4893067, 331147, 698795]
/-- Ordered certificate data `quadCut2r1x10_cuts_t22` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t22 : List Nat :=
  [622755, 2757795, 667811, 2768323, 1552837, 662851, 1487010, 668834, 1723747, 674250, 2768331,
    629923, 622981, 2768328, 2592297, 499241, 466409, 531945, 1511913, 505382, 1813825, 502310,
    2560480, 3649792, 371238, 4865482, 2768232, 2768200, 3816810, 3816704, 3816800, 662987,
    703520, 704000, 2804239, 2804192, 707072, 674304, 709120, 3816608, 1711264, 2596000, 331014,
    3644737, 2669793, 4758849, 2669889, 572743, 671047, 673095, 4691370, 496961, 703914, 1752487,
    562497]
/-- Ordered certificate data `quadCut2r1x10_cuts_t23` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_t23 : List Nat :=
  [4791459, 3751362, 3743171, 433605, 1646021, 703947, 590283, 2691434, 596419, 2693579, 700875,
    5741986, 4791394, 3743081, 2596201, 3742947, 2694439, 662915, 629825, 3906978, 4963746,
    233996, 2432524, 2563584, 2596352, 3575076, 467008, 2326823, 262530, 1318412, 4530700,
    3742946, 4791458, 3742949, 4791589, 2702499, 675364, 675108, 1383973, 641577, 674345, 675369,
    675332, 675337, 1723952, 733541, 3906818, 2858408]

private theorem ok_t0 : validCell 18 24 moves L1 L2 10 0 quadCut2r1x10_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 10 1 quadCut2r1x10_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 10 2 quadCut2r1x10_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 10 3 quadCut2r1x10_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 10 4 quadCut2r1x10_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 10 5 quadCut2r1x10_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 10 6 quadCut2r1x10_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 10 7 quadCut2r1x10_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 10 8 quadCut2r1x10_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 10 9 quadCut2r1x10_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 10 10 quadCut2r1x10_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 10 11 quadCut2r1x10_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 10 12 quadCut2r1x10_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 10 13 quadCut2r1x10_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 10 14 quadCut2r1x10_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 10 15 quadCut2r1x10_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 10 16 quadCut2r1x10_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 10 17 quadCut2r1x10_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 10 18 quadCut2r1x10_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 10 19 quadCut2r1x10_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 10 20 quadCut2r1x10_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 10 21 quadCut2r1x10_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 10 22 quadCut2r1x10_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 10 23 quadCut2r1x10_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x10_cuts_r1_x10` for the quad cut2r1x10 case. -/
noncomputable def quadCut2r1x10_cuts_r1_x10 : List (List Nat) :=
  [quadCut2r1x10_cuts_t0, quadCut2r1x10_cuts_t1, quadCut2r1x10_cuts_t2, quadCut2r1x10_cuts_t3,
    quadCut2r1x10_cuts_t4, quadCut2r1x10_cuts_t5, quadCut2r1x10_cuts_t6, quadCut2r1x10_cuts_t7,
    quadCut2r1x10_cuts_t8, quadCut2r1x10_cuts_t9,
    quadCut2r1x10_cuts_t10, quadCut2r1x10_cuts_t11, quadCut2r1x10_cuts_t12,
      quadCut2r1x10_cuts_t13, quadCut2r1x10_cuts_t14, quadCut2r1x10_cuts_t15,
      quadCut2r1x10_cuts_t16, quadCut2r1x10_cuts_t17, quadCut2r1x10_cuts_t18,
    quadCut2r1x10_cuts_t19, quadCut2r1x10_cuts_t20, quadCut2r1x10_cuts_t21,
      quadCut2r1x10_cuts_t22, quadCut2r1x10_cuts_t23]

theorem cut_r1_x10 : validRepRound 18 24 moves L1 L2 10 quadCut2r1x10_cuts_r1_x10 = true := by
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
