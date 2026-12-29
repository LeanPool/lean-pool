/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x7 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x7_cuts_t0` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t0 : List Nat :=
  [844224, 1840584, 594532, 805316, 1350881, 721059, 3866853, 3377479, 3866851, 3056800]
/-- Ordered certificate data `quadCut6r2x7_cuts_t1` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t1 : List Nat := [2564516,401869,232873,2690473,597417]
/-- Ordered certificate data `quadCut6r2x7_cuts_t2` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t2 : List Nat :=
  [706723, 4882757, 299626, 566464, 4392396, 198126, 3704302, 3709422, 4294054, 4900321, 2983337,
    906829, 560609, 4787693, 2788845, 757126, 757131, 4392364, 3704297, 198124, 198125, 5807658]
/-- Ordered certificate data `quadCut6r2x7_cuts_t3` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t3 : List Nat :=
  [657897, 3024033, 1973605, 295109, 590021, 660741, 3446213, 660933, 2532806, 3446216, 1713608,
    4990408, 807368, 939168, 3035589, 2621802, 3546144, 969857, 3311049, 1902056, 605677, 198058,
    2295104, 1246624, 198080, 198090, 198093, 2892962, 2896034, 789059, 806467, 5507684, 5546597,
    937539, 2729576, 2888962, 807173, 807365, 3446210, 2889154, 2893250, 789106, 2903666, 920131]
/-- Ordered certificate data `quadCut6r2x7_cuts_t4` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t4 : List Nat :=
  [896452, 3719745, 574030, 4767873, 909572, 1937860, 2196008, 2523461, 197093, 429611, 2922988,
    2766378, 4620778, 3819041, 2771495, 625193, 1818916, 672036, 4053536, 2998560, 2818608,
    4971049, 1250560, 5806369, 3985604, 3578185, 660841, 2299176, 4053552, 538919, 919841,
    2197034, 2735657, 2558241]
/-- Ordered certificate data `quadCut6r2x7_cuts_t5` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t5 : List Nat :=
  [3510852, 2654497, 5806369, 5671298, 3880166, 3610912, 2661569]
/-- Ordered certificate data `quadCut6r2x7_cuts_t6` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t6 : List Nat :=
  [539072, 2691597, 767363, 2872708, 693700, 759236, 2930051, 6153607, 2872772, 2861515, 2656801,
    4655233, 2930817, 4688331, 4819403, 4295150, 3784235, 3784238, 2228322, 5038662, 3680877,
    3717574, 2855371, 2902507, 3917222, 332896, 6153446, 3987718, 4768192, 3956198, 772587,
    3956203, 539078, 903360, 5022950, 739744, 2939272, 4293003, 726540, 739853, 3073416, 492905,
    4261225, 4261419, 4818475, 493001, 4261323, 3638731, 4818379, 4818281, 493097, 3784233,
    3638827, 2590254, 564678, 564646, 5709254, 2887017, 3982758, 1969514, 844262, 462182, 4621641,
    3245546, 1645990, 4656518, 5016966, 1477994, 2919914, 4765889, 2930881, 2919818, 1509665,
    4623754, 472451]
/-- Ordered certificate data `quadCut6r2x7_cuts_t7` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t7 : List Nat :=
  [2999688, 792868, 5801574, 4076938, 4732458, 4863530, 1720874, 2501093, 1720647]
/-- Ordered certificate data `quadCut6r2x7_cuts_t8` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t8 : List Nat :=
  [3843364, 5940708, 2794985, 2805225, 753762, 504194, 2863490, 769410, 3637730, 3915234, 4959715,
    3644908, 5881324, 2801132, 3915244, 3853804, 773612, 1816045, 4963746, 1552812, 1818028,
    3837420, 3915245, 5881325, 3919341, 6005990, 697541, 4075881, 760368, 3447013, 760327,
    2955787, 2398759, 4957799, 6006385, 5747106, 1540194, 492003, 301381, 301382, 301383, 3578214,
    530918, 3679718, 1975783, 2923013, 4004357, 6120965, 760326, 6065673, 2628134, 3916326,
    530991, 3021378, 3021387, 2628198, 934507, 531055, 858469, 200201, 5675558, 5678630, 4961830,
    3843398, 868843, 2532901, 3683878, 1972779, 3548715, 930347, 934443, 3447397, 3447398,
    3843686, 2398823, 3447409, 2631279, 697957, 662064, 3751361]
/-- Ordered certificate data `quadCut6r2x7_cuts_t9` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t9 : List Nat :=
  [458849, 589921, 2700737, 1348805, 201958, 5444805, 4495557, 2870499, 300646, 2791750, 2890279,
    3021415, 760038, 4887973, 199173, 5543525, 301679, 3038791, 1822279, 3034695, 2532837,
    3038759, 4800609, 917798, 2888960, 926982, 5117184, 759240, 1807616]
/-- Ordered certificate data `quadCut6r2x7_cuts_t10` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t10 : List Nat :=
  [3921091, 4967651, 1756579, 658791, 1757603, 909634]
/-- Ordered certificate data `quadCut6r2x7_cuts_t11` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t11 : List Nat := [697541,632165,763238,2958694,2870627,922917]
/-- Ordered certificate data `quadCut6r2x7_cuts_t12` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t12 : List Nat :=
  [4056512, 759110, 704906, 3806634, 704940, 2768389, 2758157, 1757315, 5936550, 639404, 2561352,
    1807846, 4724202, 4855274, 759274, 4866538, 2867690, 3920362, 5772781, 660973, 672237,
    4699653, 2766341, 2528774, 1807974, 735848, 3806826, 759402, 774762, 2758253, 3806831,
    4068975, 2871919, 3806832, 4832645, 2965734, 868935, 2933030, 2917670, 3678790, 3968294,
    775427, 865542, 636165, 5063146, 2973162, 5772909, 866920, 1578602, 4068911, 5951747, 2766085,
    4903235, 4903240, 2970088, 5051882, 6115818, 4003338, 709219, 709226, 971907, 675077, 840898,
    3981508, 524871, 3018022, 1969542, 1576166, 5030116, 3968230, 2932966, 2974950, 1884455,
    3034406, 3040550, 5028068, 2636068, 1882407, 3020166, 5024324, 1756353, 4068546, 4068738]
/-- Ordered certificate data `quadCut6r2x7_cuts_t13` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t13 : List Nat :=
  [297350, 5907974, 2758982, 3347978, 2759178, 924007, 300422, 4494854, 4855302, 2397708, 2757960,
    3312006, 2758152, 2758981, 6082914, 928103, 2364741, 2762252, 936327, 3839171, 3839235,
    493958, 3806630, 2790822, 2790824, 3806634, 2758157, 3035686, 667139, 708867, 703875, 709027,
    2904325, 668997, 789896, 1843461, 4461896, 2761029, 3035622, 2758120, 3020264, 3035624,
    2758125, 4855311, 1971814, 3035750, 1971816, 3035752, 1971823, 670049, 2954762, 1921546,
    918790, 708931, 628138, 4887978, 3854762, 398858, 3813898, 3015877, 3572997, 689539, 494979,
    2590086, 3835272, 3020303, 5132815, 1971824, 5936586, 857546, 5936589, 667151, 3020296,
    668208, 6181424, 3015941, 6181423, 165480, 6181489, 2790856, 5936579, 3035688, 656579,
    2790854, 709028, 571745, 673121, 1348165, 1347746, 923143, 923111, 1712389, 2264588, 2264586,
    2756106, 4362528, 2264584, 1349122]
/-- Ordered certificate data `quadCut6r2x7_cuts_t14` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t14 : List Nat :=
  [701921, 2972096, 2975168, 911816, 5018222, 5083758, 4056686, 2231910, 4787590, 429451, 2766344,
    2692483, 658628, 2806084, 840004, 2264454, 2692486, 708868, 774666, 767499, 660675, 708931,
    5936515, 2804099, 5934468, 5936522, 774467, 4885828, 5934474, 431622, 661091, 661094, 661098,
    661104, 865541, 2025735, 430607, 1741282, 2524422, 3802440, 5062154, 671043, 3814662, 3802438,
    671235, 2768394, 671331, 1414762, 2764394, 872970, 4963850, 2688390, 5478002, 878090, 2196870,
    2755908, 822596]
/-- Ordered certificate data `quadCut6r2x7_cuts_t15` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t15 : List Nat :=
  [2524646, 2872646, 595338, 366115, 3845443, 2790726, 1807878, 661000, 364067, 3814960, 708931,
    1757512, 1804806, 3839171, 708867, 1756422, 2623910, 3770790, 428550, 166413, 536045, 6005224,
    5609069, 3773859, 6017514, 3675750, 4360816, 3937704, 667183, 857414, 875846, 3839370,
    2758156, 4855338, 2758188, 366124, 660970, 4862474, 661007, 5934211, 3835203, 2790724,
    1836358, 3953990, 923108, 667114, 2768394, 5609066, 398826, 928228, 2863594, 2872643, 4087270,
    938472, 1803590, 4959722, 3028518, 1453615, 767494, 2600490, 2602544, 1858886, 363843, 361795,
    3476964, 5090831, 3410050, 2361508, 2467332, 395426, 166466, 725572, 1314946, 2430436,
    4014502]
/-- Ordered certificate data `quadCut6r2x7_cuts_t16` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t16 : List Nat :=
  [5574981, 534854, 3740033, 3740037, 3674506, 1681770, 2768166, 3739969, 3739973, 2869633,
    2703754, 774593, 3643874, 856326, 922022, 6101546, 2959920, 5057062, 2762081, 2762123,
    1788354, 2852960, 2754944, 2852928, 739619, 759906, 2970156, 891301, 4037034, 3344704,
    2919818, 826762, 2666880, 2727466]
/-- Ordered certificate data `quadCut6r2x7_cuts_t17` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t17 : List Nat :=
  [3001706, 2733418, 6136137, 898410, 3001930, 3001931, 739425, 2295906, 757128, 2533701, 426599,
    668262, 426610, 754290, 3015282, 941682, 4002279, 4002343, 889062, 4592230, 5918246, 660070,
    2967018, 911850, 591970, 2968707, 3739074, 4057280, 903364, 1641892, 5836198, 233702, 269638,
    4037958, 893254, 1311114, 266730, 2957802, 4037993, 233065, 4459849, 2985289, 1679850,
    6160999, 918087, 3014884, 941639, 1802855, 941671, 2720356, 1901156, 754247, 3997827, 870497,
    4020321]
/-- Ordered certificate data `quadCut6r2x7_cuts_t18` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t18 : List Nat :=
  [659782, 2862465, 367020, 2228741, 2499975, 2500007, 399788, 370092, 2663917, 3211781, 166512,
    395888, 3869296, 3279365, 2830948, 2011748, 2021988, 5050886, 6066438, 2970118, 895465,
    5017954, 826498, 828546, 1347714, 592160, 2689600, 2704962, 592457, 596098, 1608066, 3712386,
    566700, 2926060, 6076908, 6216260, 4119154, 4118756, 2829540, 2829892, 2828871, 3545152]
/-- Ordered certificate data `quadCut6r2x7_cuts_t19` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t19 : List Nat :=
  [794094, 3780803, 759241, 635398, 2430215, 767269, 1715587, 4565473, 4863305, 4561388, 2732644,
    3582535, 6010441, 2733635, 865859, 1920579, 1845831, 3956302, 2332105, 2901480, 4959815,
    3550727, 798286, 1845511, 759079]
/-- Ordered certificate data `quadCut6r2x7_cuts_t20` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t20 : List Nat :=
  [3483184, 2429517, 2262432, 2429453, 1840641, 802401, 977985, 968033, 2008523, 1607213]
/-- Ordered certificate data `quadCut6r2x7_cuts_t21` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t21 : List Nat :=
  [888326, 754023, 6010379, 1081963, 2589265, 3899883, 3342959, 6019590, 3934338]
/-- Ordered certificate data `quadCut6r2x7_cuts_t22` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t22 : List Nat :=
  [3869989, 735525, 833832, 538048, 1881545, 4023592, 2561313, 1881536, 531908, 573889, 4037762,
    5815749, 566721, 5807557, 4733381, 2563529, 472521, 3611937, 5709249, 472512]
/-- Ordered certificate data `quadCut6r2x7_cuts_t23` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_t23 : List Nat :=
  [1881572, 2917988, 466377, 844362, 3816009, 3410084, 2793636]

private theorem ok_t0 : validCell 20 30 moves L2 L3 7 0 quadCut6r2x7_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 7 1 quadCut6r2x7_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 7 2 quadCut6r2x7_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 7 3 quadCut6r2x7_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 7 4 quadCut6r2x7_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 7 5 quadCut6r2x7_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 7 6 quadCut6r2x7_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 7 7 quadCut6r2x7_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 7 8 quadCut6r2x7_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 7 9 quadCut6r2x7_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 7 10 quadCut6r2x7_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 7 11 quadCut6r2x7_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 7 12 quadCut6r2x7_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 7 13 quadCut6r2x7_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 7 14 quadCut6r2x7_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 7 15 quadCut6r2x7_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 7 16 quadCut6r2x7_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 7 17 quadCut6r2x7_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 7 18 quadCut6r2x7_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 7 19 quadCut6r2x7_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 7 20 quadCut6r2x7_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 7 21 quadCut6r2x7_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 7 22 quadCut6r2x7_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 7 23 quadCut6r2x7_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x7_cuts_r2_x7` for the quad cut6r2x7 case. -/
noncomputable def quadCut6r2x7_cuts_r2_x7 : List (List Nat) :=
  [quadCut6r2x7_cuts_t0, quadCut6r2x7_cuts_t1, quadCut6r2x7_cuts_t2, quadCut6r2x7_cuts_t3,
    quadCut6r2x7_cuts_t4, quadCut6r2x7_cuts_t5, quadCut6r2x7_cuts_t6, quadCut6r2x7_cuts_t7,
    quadCut6r2x7_cuts_t8, quadCut6r2x7_cuts_t9,
    quadCut6r2x7_cuts_t10, quadCut6r2x7_cuts_t11, quadCut6r2x7_cuts_t12, quadCut6r2x7_cuts_t13,
      quadCut6r2x7_cuts_t14, quadCut6r2x7_cuts_t15, quadCut6r2x7_cuts_t16, quadCut6r2x7_cuts_t17,
      quadCut6r2x7_cuts_t18,
    quadCut6r2x7_cuts_t19, quadCut6r2x7_cuts_t20, quadCut6r2x7_cuts_t21, quadCut6r2x7_cuts_t22,
      quadCut6r2x7_cuts_t23]

theorem cut_r2_x7 : validRepRound 20 30 moves L2 L3 7 quadCut6r2x7_cuts_r2_x7 = true := by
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
