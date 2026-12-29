/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x11 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x11_cuts_t0` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t0 : List Nat :=
  [870595, 955875, 2949382, 3577152, 431168, 2987072, 6140992, 431426, 4718920, 431586, 939562,
    1990918, 941312, 472386, 2897224, 892416, 792066, 3945730, 800066]
/-- Ordered certificate data `quadCut3r1x11_cuts_t1` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t1 : List Nat :=
  [2562274, 1182247, 3609127, 496167, 900354, 2722114, 5881154, 3641890, 3345571, 2560226, 695851,
    6010400, 2897440, 2907680, 799265, 267814, 791942, 2889132, 529920, 4462125, 3711521, 2888768,
    2889088, 3937666, 1351712, 1679777, 395586, 635202, 954796, 736450, 3641602, 463266, 954792,
    2026891, 2991466, 629194, 632266, 629196, 2701377, 733577, 954763, 725420, 973228, 964994,
    2021762, 3061825, 2014466, 907522, 978178, 2013569, 965697, 965889, 954626, 954786, 3909129,
    2729253, 3777993, 3548617, 2732489, 1811972, 3548681, 402945, 337417, 698889, 639489, 561607,
    1987814]
/-- Ordered certificate data `quadCut3r1x11_cuts_t2` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t2 : List Nat :=
  [2902534, 2905606, 504002, 4960678, 595206, 2869670, 2821506, 1781986, 396515, 2569729, 3544162,
    2869574, 3813869, 672268, 3817997, 872801, 2761164, 957826, 1716646, 3953121, 1716710,
    1716742, 672262, 3854827, 757094, 775689, 1750500, 975207, 2905569, 672129, 672136, 2729120,
    2799073, 4830689, 2625004, 666017, 1707565, 2296201, 3803529, 788873, 3807625, 5001609,
    3807689, 2297292, 2759116, 2755052]
/-- Ordered certificate data `quadCut3r1x11_cuts_t3` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t3 : List Nat :=
  [2397280, 2397664, 6034912, 796128, 2528418, 2659393, 2591042, 3548482, 402794, 2663489,
    2895936, 890339, 2564290, 2820290, 2820226, 3868868, 100676, 1542470, 1247556, 6035785,
    2296292, 1247722, 3837320, 3246210, 100674, 2821250, 872801, 2361538, 1509570, 399907,
    1673706, 1247524, 1247721]
/-- Ordered certificate data `quadCut3r1x11_cuts_t4` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t4 : List Nat :=
  [769186, 926114, 2852165, 4621640, 3678465, 532577, 2924641, 6078561, 532739, 2020677, 3850568,
    536835, 704771, 3850563, 977217, 829985, 696867, 532899, 975368]
/-- Ordered certificate data `quadCut3r1x11_cuts_t5` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t5 : List Nat :=
  [2801189, 2905637, 500037, 604323, 5061093, 2964965, 2754851, 1718499, 461026, 2634272, 877100,
    1851812, 939463, 2905504, 734496, 734537, 2525609, 728544, 1772047, 2665665, 2900384, 4768160,
    2230633, 2822505, 2231689, 691593, 2821513, 2822537, 5985673, 2822539, 2821545, 2823529,
    2564194, 2964741, 776640, 734761, 3880495, 2832877, 1784293, 3888544, 1784229, 734757,
    1784357, 2906573, 854469, 928035]
/-- Ordered certificate data `quadCut3r1x11_cuts_t6` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t6 : List Nat :=
  [2494691, 1248775, 3545607, 596487, 2657539, 4801795, 837955, 3742211, 2496739, 3279042,
    4009516, 2665867, 2665862, 2567563, 2668939, 1912356, 3616300, 470560, 368172, 794156, 570912,
    434721, 1414176, 4462095, 629095, 561512, 6111745, 2023653, 797198, 702976, 2802177, 2971137,
    267781, 696613, 2793961, 3773952, 2793569, 2793761, 3842339, 1611232, 462083, 571651, 924137,
    673955, 3742019, 399843, 924138, 1992137, 568680, 561513, 2928072, 2601056, 670089, 924105,
    661993, 938473, 936032, 936256, 923971, 1984835, 924131, 930083, 1986851, 3027040, 1978656,
    840003, 943427]
/-- Ordered certificate data `quadCut3r1x11_cuts_t7` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t7 : List Nat :=
  [2465857, 2466209, 5939617, 699809, 2728032, 2690307, 2629827, 2731104, 3616003, 470472,
    1183144, 1609128, 1182980, 1183108, 2231716, 1183148, 463362, 2799713, 827810, 2495651,
    776640, 2264227, 1445027, 2755747, 2755715, 3804324, 100612, 1641733, 5935496, 2885961,
    3246211, 100611, 2754691]
/-- Ordered certificate data `quadCut3r1x11_cuts_t8` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t8 : List Nat := [538155,462148,771367,560682,594183]
/-- Ordered certificate data `quadCut3r1x11_cuts_t9` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t9 : List Nat := [2434498]
/-- Ordered certificate data `quadCut3r1x11_cuts_t10` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t10 : List Nat :=
  [2935873, 2795585, 707649, 2729025, 764324, 675273, 739520, 837826, 2196004, 1507873, 2621953,
    774404, 802272, 862273, 2669863, 1883431, 1885479, 655717, 2702498, 721286, 974219]
/-- Ordered certificate data `quadCut3r1x11_cuts_t11` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t11 : List Nat := [967107,2805153]
/-- Ordered certificate data `quadCut3r1x11_cuts_t12` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t12 : List Nat := [538126,497991,395524,625160,871815]
/-- Ordered certificate data `quadCut3r1x11_cuts_t13` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t13 : List Nat :=
  [2999392, 2890848, 803936, 2665568, 2164228, 874820, 706977, 1443328, 2524704, 760928, 2738567,
    1952135, 1953159, 722374, 656677, 944585, 2702531, 859620, 738699, 670881, 900259]
/-- Ordered certificate data `quadCut3r1x11_cuts_t14` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t14 : List Nat := [2465123]
/-- Ordered certificate data `quadCut3r1x11_cuts_t15` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t15 : List Nat := [931170,2901472]
/-- Ordered certificate data `quadCut3r1x11_cuts_t16` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t16 : List Nat :=
  [869798, 369827, 568738, 702982, 6102475, 2628961, 787913, 1991009, 3038667, 3038699, 2600421,
    4963813, 502944, 503168, 601536, 3911109, 699874, 199171, 700612, 504004]
/-- Ordered certificate data `quadCut3r1x11_cuts_t17` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t17 : List Nat :=
  [919810, 1515970, 2630082, 1587650, 4295010, 1284515, 764992, 769410, 1903076, 666146, 597318,
    600390]
/-- Ordered certificate data `quadCut3r1x11_cuts_t18` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t18 : List Nat :=
  [757259, 790030, 3914850, 2597986, 762978, 763074, 633378, 1549858, 802086, 795942, 2858530,
    802145, 3482085, 3072359, 262626, 2556417, 2566657, 764421, 468128, 469509, 768517, 468256,
    696738]
/-- Ordered certificate data `quadCut3r1x11_cuts_t19` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t19 : List Nat :=
  [3647010, 2660580, 4395236, 1315044, 268580, 2599458, 4898881, 668068]
/-- Ordered certificate data `quadCut3r1x11_cuts_t20` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t20 : List Nat :=
  [773605, 369858, 632291, 4123083, 4123085, 2696614, 5065126, 599233, 599329, 501089, 4007270,
    2020800, 796067, 604324, 800932, 134690, 799269, 6007243, 2533824, 688523]
/-- Ordered certificate data `quadCut3r1x11_cuts_t21` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t21 : List Nat :=
  [690731, 854574, 2967650, 2698338, 863330, 863395, 564739, 1650179, 165283, 2491936, 2498080,
    792035, 404673, 400934, 859686, 864806, 404865, 706949, 699781, 2959875, 3380646, 707008,
    3036615]
/-- Ordered certificate data `quadCut3r1x11_cuts_t22` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t22 : List Nat :=
  [953667, 1447267, 2528611, 1487203, 4295107, 1805732, 728579, 498949, 502021, 861281, 870691,
    1380834]
/-- Ordered certificate data `quadCut3r1x11_cuts_t23` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_t23 : List Nat :=
  [3747331, 2694659, 4994144, 735716, 4395236, 2724068, 1250532, 168324]

private theorem ok_t0 : validCell 18 30 moves L1 L2 11 0 quadCut3r1x11_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 11 1 quadCut3r1x11_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 11 2 quadCut3r1x11_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 11 3 quadCut3r1x11_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 11 4 quadCut3r1x11_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 11 5 quadCut3r1x11_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 11 6 quadCut3r1x11_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 11 7 quadCut3r1x11_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 11 8 quadCut3r1x11_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 11 9 quadCut3r1x11_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 11 10 quadCut3r1x11_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 11 11 quadCut3r1x11_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 11 12 quadCut3r1x11_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 11 13 quadCut3r1x11_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 11 14 quadCut3r1x11_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 11 15 quadCut3r1x11_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 11 16 quadCut3r1x11_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 11 17 quadCut3r1x11_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 11 18 quadCut3r1x11_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 11 19 quadCut3r1x11_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 11 20 quadCut3r1x11_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 11 21 quadCut3r1x11_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 11 22 quadCut3r1x11_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 11 23 quadCut3r1x11_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x11_cuts_r1_x11` for the quad cut3r1x11 case. -/
noncomputable def quadCut3r1x11_cuts_r1_x11 : List (List Nat) :=
  [quadCut3r1x11_cuts_t0, quadCut3r1x11_cuts_t1, quadCut3r1x11_cuts_t2, quadCut3r1x11_cuts_t3,
    quadCut3r1x11_cuts_t4, quadCut3r1x11_cuts_t5, quadCut3r1x11_cuts_t6, quadCut3r1x11_cuts_t7,
    quadCut3r1x11_cuts_t8, quadCut3r1x11_cuts_t9,
    quadCut3r1x11_cuts_t10, quadCut3r1x11_cuts_t11, quadCut3r1x11_cuts_t12,
      quadCut3r1x11_cuts_t13, quadCut3r1x11_cuts_t14, quadCut3r1x11_cuts_t15,
      quadCut3r1x11_cuts_t16, quadCut3r1x11_cuts_t17, quadCut3r1x11_cuts_t18,
    quadCut3r1x11_cuts_t19, quadCut3r1x11_cuts_t20, quadCut3r1x11_cuts_t21,
      quadCut3r1x11_cuts_t22, quadCut3r1x11_cuts_t23]

theorem cut_r1_x11 : validRepRound 18 30 moves L1 L2 11 quadCut3r1x11_cuts_r1_x11 = true := by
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

end Sun273568.Quad.Prune3
