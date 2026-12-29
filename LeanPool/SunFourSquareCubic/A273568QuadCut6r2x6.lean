/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x6_cuts_t0` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t0 : List Nat :=
  [1551788, 2263629, 2633132, 2895436, 5769805, 366157, 2633293, 2591142, 2633292, 3955276,
    2904684, 6052460, 2830723, 1585731, 6177349, 3649731, 825669, 6084934, 2923045, 2659914,
    3970634, 3348049, 3970641, 1874513, 3970637, 836173, 836177, 3544652, 864643, 6117770,
    3854916, 3887692, 3881550, 721357, 4919884, 668236, 3887694, 727427, 3879372, 4934093,
    3639885, 661955, 2820517, 2820677, 2361728, 854400, 886912, 1960064, 395684, 724396, 724588,
    3770791, 2558532, 740973, 3901667, 739749, 461383, 887140, 2659690, 2972036, 2263627, 5031338,
    5018949, 4692517, 202283, 2656683, 604621, 1718733, 2560583, 766179, 4688291, 3639875,
    2937258, 2929187, 4046371, 4046019, 2770314, 5016133, 3708229, 3970629, 831683, 2835845,
    2929190, 824517, 824646]
/-- Ordered certificate data `quadCut6r2x6_cuts_t1` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t1 : List Nat :=
  [2904194, 803394, 2888268, 4923681, 727361, 2595426, 2533668, 2533636, 1619236, 2533672,
    2634288, 268833, 398885, 5019173, 1876525, 4593200, 3675696]
/-- Ordered certificate data `quadCut6r2x6_cuts_t2` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t2 : List Nat :=
  [3878514, 696903, 2671174, 3815684, 667234, 460896, 3684448, 5704096, 1837152, 2902112, 6031939,
    809347, 5900712, 4825351, 696583, 5951751, 4926892, 3878348, 369224, 696904, 1772109, 4927053,
    2829902, 3617216, 788707, 2361927, 690759, 2704971, 5782658, 3508850, 1822980, 756130, 756136,
    494146, 2460258, 2829929, 756301, 2829737, 2892295, 100845, 723437, 3246607, 769154, 729705,
    1378926, 2525666, 428642, 330347, 2984556, 887073, 428322, 887177, 4524489, 428521, 895492,
    1778153, 6048259, 739821, 4801072, 2933153, 788941]
/-- Ordered certificate data `quadCut6r2x6_cuts_t3` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t3 : List Nat :=
  [2890978, 2906499, 2829772, 809344, 4766147, 801091, 801088, 6048067, 6036708, 3744100, 2906723,
    4987491, 2464370, 5970546, 1474820, 430569, 902466, 568780]
/-- Ordered certificate data `quadCut6r2x6_cuts_t4` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t4 : List Nat :=
  [5613959, 633256, 3880515, 724396, 4936268, 5967405, 659681, 2736641, 2723872, 2462318]
/-- Ordered certificate data `quadCut6r2x6_cuts_t5` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t5 : List Nat :=
  [1550596, 1551746, 3514754, 4462985, 2365835, 4463113, 893513, 2593026, 3477767, 3608839,
    5712135, 5575239, 269705, 3940450, 3940514, 2891939, 2625857, 3772737, 626849, 5000517,
    5607873, 4696322, 2429154, 2429186, 3309889, 790986, 622913, 4934817, 430689, 2906275, 501890,
    437476, 1949282, 2697703, 2621761, 5902945, 2692583, 3739116, 969095, 3837058, 5934466]
/-- Ordered certificate data `quadCut6r2x6_cuts_t6` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t6 : List Nat :=
  [5411329, 430666, 3952037, 787024, 6119949, 6029902, 2533606, 2569607, 3479087, 862433]
/-- Ordered certificate data `quadCut6r2x6_cuts_t7` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t7 : List Nat :=
  [2566407, 4527655, 4462987, 694699, 3347972, 2365961, 5511691, 436451, 4928771, 3582215, 301579,
    2824323, 2824355, 3872932, 4526497, 3477825, 5771585, 3680577, 1610050, 2664772, 1611268,
    3509511, 731688, 429319, 4994275, 633319, 2906275, 4755780, 3477633, 2429252, 2559239,
    6105575, 627777, 561282, 1754596, 2495073, 2982018, 930305, 6128132, 3539568, 2502241]
/-- Ordered certificate data `quadCut6r2x6_cuts_t8` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t8 : List Nat :=
  [725382, 3955212, 3936550, 3955206, 3885606, 1853990, 1858086, 5677612, 729646, 2906672,
    4993219, 2892334, 631244, 2723277, 724494, 626286, 134695, 724526, 1773104, 939268, 936420,
    638567, 707044, 3036644, 4896996, 4696686, 632993, 502378, 3641966, 2728098, 910531, 1888806,
    1888812, 2989251, 1814690, 2497729, 5639298, 1847846, 2863558, 2994371, 5643459, 931361,
    930977, 3650112, 2164140, 3977766, 2917964, 3980876, 2930257, 3977798, 2623052, 787840,
    802176, 394624]
/-- Ordered certificate data `quadCut6r2x6_cuts_t9` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t9 : List Nat :=
  [332359, 1413345, 790753, 796897, 332353, 2906626, 734405, 1839425, 3641802, 3648010, 3648014,
    3717644, 332267, 3753452, 2701704, 1479114, 505290, 5745262, 334119, 3510631, 1517958, 964131,
    786990]
/-- Ordered certificate data `quadCut6r2x6_cuts_t10` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t10 : List Nat :=
  [3955072, 1782208, 3944896, 1857984, 2906572, 793134, 432688, 2523729, 4933792, 3873326,
    5872142, 797184, 2906636, 3877216, 4756015, 430307, 561640, 2665007, 3577987, 775328, 1924544,
    1924622, 3843232, 1886339, 3744992, 5832834, 786988, 426543, 328129, 1835468, 786990, 978242,
    963170, 570849, 897634, 3075682, 5095489, 969955, 970183, 3753382, 5842080, 3918240, 722438,
    738822, 3900941, 2868749, 3918272, 3919309, 3606029, 591366, 2164304, 3852448, 2935328,
    1788352]
/-- Ordered certificate data `quadCut6r2x6_cuts_t11` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t11 : List Nat :=
  [3707272, 3713576, 2658860, 2906500, 1779975, 332199, 805984, 725217, 1381601, 731361, 332193,
    1681960, 640552, 5804591, 2637324, 332393, 3650160, 2634250, 3478817, 266593, 1577472, 937413,
    724526]
/-- Ordered certificate data `quadCut6r2x6_cuts_t12` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t12 : List Nat :=
  [5769798, 2603424, 2601385, 526533, 2635973, 1771717, 3937840, 723105, 4626753, 891201, 6154561,
    2296225, 202154, 3937837, 1837645, 4986445, 4986448, 887201, 891297, 6097482, 3752486,
    4014402, 891306, 3937773, 809477, 5966245, 3879109, 857572, 1182255, 625124, 133609, 3836431,
    2722404, 624996, 690535, 692610, 690699, 4327979, 625259, 4765826, 3312109, 1926466, 559524,
    2263524, 2889195, 821828, 821834, 821837, 2824577, 2889291, 66162, 789106, 2163308, 836738,
    793067, 5714380, 723537, 2865735, 5976453, 1841771, 799346]
/-- Ordered certificate data `quadCut6r2x6_cuts_t13` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t13 : List Nat :=
  [3545378, 5783077, 5973057, 2906629, 737541, 737542, 809478, 2889264, 5976325, 3875969, 633451,
    2906597, 4923877, 2364909, 6037997, 1674562, 703748, 497200]
/-- Ordered certificate data `quadCut6r2x6_cuts_t14` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t14 : List Nat :=
  [690370, 2296326, 5704269, 657926, 3610125, 2656832, 3610189, 2561616, 1611344, 1757378, 592450,
    1653157, 2902533, 3508813, 870925, 3951152, 2886211, 790097, 4991501, 2974221, 2900525,
    2974253, 4993617, 2886051, 860709, 2698765, 2656845, 5003791, 4057506, 795141, 674309,
    2704544, 5001736, 768461, 2862669, 768589, 5004544, 2600360, 3911080, 2466253, 1810893,
    2862541, 762115, 2859459, 6207907, 2906637, 2972175, 3872269, 366157, 690466, 2600232,
    2904578, 2460073, 4963912, 4959491, 4760003, 369097, 2591305, 786959, 787024, 2623906,
    3574337, 800335, 2918561, 526753, 799299, 3911075, 3648771, 2965000, 2973256, 2802848,
    4950435, 765024, 765184, 2869696, 772256, 2869701, 2899459, 537169, 1917521, 837793, 3705253,
    4753989, 2632097, 3851717]
/-- Ordered certificate data `quadCut6r2x6_cuts_t15` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t15 : List Nat :=
  [2828813, 4987239, 794887, 4020354, 735652, 2724194, 2662884, 2724162, 2724202, 1686882, 268743,
    3616204, 1808974, 2701772, 601539, 4959683, 4795852]
/-- Ordered certificate data `quadCut6r2x6_cuts_t16` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t16 : List Nat :=
  [893120, 5742080, 2627970, 3678722, 2823693, 5980685, 3479980, 2635341, 534658, 534916, 2998861,
    1950276, 2629696, 2630144, 1951136, 4013408, 493120, 3718720, 1916480, 1916491, 4047264,
    4046336]
/-- Ordered certificate data `quadCut6r2x6_cuts_t17` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t17 : List Nat :=
  [596231, 2869607, 3049074, 966223, 2000480, 1647943, 1975623, 2704712, 5130568, 603528, 701666,
    832772, 2869575]
/-- Ordered certificate data `quadCut6r2x6_cuts_t18` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t18 : List Nat :=
  [2998688, 1911076, 2795814, 2762246, 2970118, 862660, 862665, 526763, 4007526]
/-- Ordered certificate data `quadCut6r2x6_cuts_t19` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t19 : List Nat :=
  [2949734, 833832, 2919912, 2793963, 2493930, 2923880, 4361770, 1510660, 3979556, 402922, 722474]
/-- Ordered certificate data `quadCut6r2x6_cuts_t20` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t20 : List Nat :=
  [1708386, 2800198, 2986336, 660002, 660011, 461385, 2956672, 2969984, 3808736]
/-- Ordered certificate data `quadCut6r2x6_cuts_t21` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t21 : List Nat :=
  [2756064, 2988649, 2687592, 770410, 2851434, 3916130, 597608, 787912, 1573186, 4555208, 2860361]
/-- Ordered certificate data `quadCut6r2x6_cuts_t22` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t22 : List Nat :=
  [3610820, 3611012, 2562438, 2734669, 1751458, 3848781, 2895436, 6044236, 2564612, 3412560,
    462978, 463362, 694464, 5809542, 1752646, 3818790, 558502, 3718566, 1721766, 1721769, 3848774,
    3851654]
/-- Ordered certificate data `quadCut6r2x6_cuts_t23` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_t23 : List Nat :=
  [3016173, 1967590, 935533, 2928929, 401729, 1449217, 2006273, 3649864, 5157192, 904321, 773442,
    635402, 2928897]

private theorem ok_t0 : validCell 20 30 moves L2 L3 6 0 quadCut6r2x6_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 6 1 quadCut6r2x6_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 6 2 quadCut6r2x6_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 6 3 quadCut6r2x6_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 6 4 quadCut6r2x6_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 6 5 quadCut6r2x6_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 6 6 quadCut6r2x6_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 6 7 quadCut6r2x6_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 6 8 quadCut6r2x6_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 6 9 quadCut6r2x6_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 6 10 quadCut6r2x6_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 6 11 quadCut6r2x6_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 6 12 quadCut6r2x6_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 6 13 quadCut6r2x6_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 6 14 quadCut6r2x6_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 6 15 quadCut6r2x6_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 6 16 quadCut6r2x6_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 6 17 quadCut6r2x6_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 6 18 quadCut6r2x6_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 6 19 quadCut6r2x6_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 6 20 quadCut6r2x6_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 6 21 quadCut6r2x6_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 6 22 quadCut6r2x6_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 6 23 quadCut6r2x6_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x6_cuts_r2_x6` for the quad cut6r2x6 case. -/
noncomputable def quadCut6r2x6_cuts_r2_x6 : List (List Nat) :=
  [quadCut6r2x6_cuts_t0, quadCut6r2x6_cuts_t1, quadCut6r2x6_cuts_t2, quadCut6r2x6_cuts_t3,
    quadCut6r2x6_cuts_t4, quadCut6r2x6_cuts_t5, quadCut6r2x6_cuts_t6, quadCut6r2x6_cuts_t7,
    quadCut6r2x6_cuts_t8, quadCut6r2x6_cuts_t9,
    quadCut6r2x6_cuts_t10, quadCut6r2x6_cuts_t11, quadCut6r2x6_cuts_t12, quadCut6r2x6_cuts_t13,
      quadCut6r2x6_cuts_t14, quadCut6r2x6_cuts_t15, quadCut6r2x6_cuts_t16, quadCut6r2x6_cuts_t17,
      quadCut6r2x6_cuts_t18,
    quadCut6r2x6_cuts_t19, quadCut6r2x6_cuts_t20, quadCut6r2x6_cuts_t21, quadCut6r2x6_cuts_t22,
      quadCut6r2x6_cuts_t23]

theorem cut_r2_x6 : validRepRound 20 30 moves L2 L3 6 quadCut6r2x6_cuts_r2_x6 = true := by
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

end Sun273568.Quad.Prune6
