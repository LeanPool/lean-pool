/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r2x5 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut6r2x5_cuts_t0` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t0 : List Nat := [467203,506152,3670179]
/-- Ordered certificate data `quadCut6r2x5_cuts_t1` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t1 : List Nat :=
  [367179, 167337, 3870313, 302573, 433776, 2769153, 1720904, 765257, 503369, 2264589, 5017193,
    3313161, 739945, 835183, 1379849, 1878537, 835087]
/-- Ordered certificate data `quadCut6r2x5_cuts_t2` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t2 : List Nat :=
  [1678914, 4594017, 1907041, 399553, 4823233, 3780801, 399555, 302537, 2920041, 3539427, 4010147,
    835779, 5033414, 524771, 4718787, 399715, 399718, 3780805, 819395, 5873250]
/-- Ordered certificate data `quadCut6r2x5_cuts_t3` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t3 : List Nat :=
  [2499747, 399947, 230990, 399979, 335438, 2897093, 2830497, 3739244, 736873, 3882276, 2833537,
    2833697, 809249, 3954980, 3887649, 3887652, 671265, 736801, 2833961, 3639777, 400547, 4728003,
    437576, 5715272, 3651913, 1541673, 2754089, 2768425, 1719850, 1485224, 2770240, 669088,
    673184, 1705514, 2669892, 796961, 3816737, 3816740, 331337, 2927177]
/-- Ordered certificate data `quadCut6r2x5_cuts_t4` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t4 : List Nat := [398598,602440,3572966]
/-- Ordered certificate data `quadCut6r2x5_cuts_t5` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t5 : List Nat :=
  [1616352, 4657508, 1806692, 462979, 4755587, 2668675, 463043, 371306, 3606086, 3913958, 5097059,
    898243, 427590, 4621507, 885955, 2668771, 5810624, 463206, 463203, 2984394]
/-- Ordered certificate data `quadCut6r2x5_cuts_t6` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t6 : List Nat :=
  [299499, 3803594, 264714, 534989, 371280, 1783272, 2831620, 861513, 599530, 2361869, 903758,
    1940906, 5081546, 3410346, 671178, 903757, 1280426]
/-- Ordered certificate data `quadCut6r2x5_cuts_t7` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t7 : List Nat :=
  [2567398, 463307, 463339, 328303, 335471, 469222, 4631747, 3819649, 2837794, 2699593, 1788297,
    2836874, 1638794, 2818442, 2771338, 2738465, 3819841, 3885377, 3854657, 695620, 2771268,
    3885380, 708932, 231914, 2989546, 533800, 4731176, 1580552, 1769865, 737794, 740866, 3850467,
    2767076, 2591278, 674250, 3887489, 3887492, 674180, 739716, 3739204]
/-- Ordered certificate data `quadCut6r2x5_cuts_t8` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t8 : List Nat :=
  [1212742, 3021418, 1978986, 3342950, 399974, 3343977, 3342954, 591144, 567919, 1607273, 164035,
    164163, 3040481, 2461196, 1412617, 2297353, 1415689, 3342822, 3345890, 658946, 3244518,
    3345894, 4855146, 4292802, 164003, 5603525, 4391138, 1710306, 4391106, 167438, 890382,
    2464263, 1939917]
/-- Ordered certificate data `quadCut6r2x5_cuts_t9` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t9 : List Nat :=
  [3541320, 365829, 398664, 3509864, 3507657, 5603938, 2430281, 361762, 3065985, 99951, 398760,
    366021, 2262477, 398497, 592426, 723537]
/-- Ordered certificate data `quadCut6r2x5_cuts_t10` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t10 : List Nat :=
  [5055810, 300290, 5543234, 3904834, 300360, 4960582, 635494, 2732262, 6016194, 635490, 2500202,
    3020104, 4068610, 2261314, 5538114, 3508641, 463471, 1414765, 535809, 536161, 4730478,
    3511757, 3681870, 2463342, 2627182, 5942733, 1587816, 820642, 3839437, 3511789, 366062,
    4394277, 4394537, 1574513, 2297392, 3343985, 198242, 132721, 602341, 2497126, 2496742,
    2497127, 2591265, 469585, 4000161, 4696689]
/-- Ordered certificate data `quadCut6r2x5_cuts_t11` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t11 : List Nat :=
  [2870464, 1212742, 1442118, 2870336, 2732226, 3911874, 3919042, 1343810, 1802562, 1946208,
    1442402, 300520, 3446250, 299492, 2661792, 2923936, 3707360, 594244, 3904962, 3912192, 164354,
    2430466, 1448458, 897648, 1212738, 3311042, 1451106, 3904834, 2499907, 2600462, 403042,
    3548778, 3539558, 1245506, 2857474, 1545674, 2601418, 2923941, 1886632, 836936, 820449,
    4085063, 4089194, 820487, 1878177, 3610786, 2297392, 3345605, 1415365, 896517, 890382,
    5871110, 5642758, 3774982, 4829702, 900622, 1453571, 1640776, 592456, 600650, 892454]
/-- Ordered certificate data `quadCut6r2x5_cuts_t12` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t12 : List Nat :=
  [1312035, 3051977, 2013641, 3278275, 463299, 3278281, 3277258, 263363, 263462, 630350, 1671626,
    491848, 3279424, 3278403, 723360, 4923753, 3212867, 3279427, 4260960, 4326560, 1773728,
    4326496, 264813, 828013, 5539043, 2230698, 1345962, 1348010, 2396581, 1872496, 263398,
    3075236, 3443245]
/-- Ordered certificate data `quadCut6r2x5_cuts_t13` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t13 : List Nat :=
  [4959520, 368896, 5611808, 4006176, 368936, 5060899, 571843, 2668707, 6112352, 571840, 2567625,
    3055912, 4104448, 2360608, 5604640, 3444228, 399950, 506085, 4327751, 4327818, 3279276,
    2560163, 2560451, 2560453, 2690436, 400876, 3902980, 4791756, 435460, 435652, 4630126,
    1352206, 885248, 1475020, 3277260, 131520, 197068, 3449424, 2532975, 6039152, 2400878,
    2531950, 3449456, 3940976, 303730, 1487304]
/-- Ordered certificate data `quadCut6r2x5_cuts_t14` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t14 : List Nat :=
  [3607848, 303367, 467240, 3443144, 5539264, 3441258, 295232, 2366793, 467172, 494985, 658924,
    3030145, 66126, 303719, 2359920, 467464]
/-- Ordered certificate data `quadCut6r2x5_cuts_t15` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t15 : List Nat :=
  [2966626, 1312035, 1508643, 4015168, 2668640, 4012128, 4015200, 1410336, 1901856, 1508800,
    1882562, 369224, 3514953, 367169, 263584, 2366880, 4012450, 1511849, 833997, 4006496, 1312032,
    3408480, 1518784, 2567462, 470464, 3616201, 3745389, 4006176, 2953632, 1647209, 2701929,
    3605955, 1180960, 2730498, 2992642, 3775042, 497953, 2230499, 1347811, 828839, 828013,
    3543264, 3279276, 1516966, 5706147, 3707299, 5808547, 4766115, 838253, 1543464, 495080,
    499177, 829827, 2992647, 884900, 4120869, 4124009, 884997, 1940708, 1949192, 904488]
/-- Ordered certificate data `quadCut6r2x5_cuts_t16` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t16 : List Nat := [929987,1880643,924134,1992259,1966671]
/-- Ordered certificate data `quadCut6r2x5_cuts_t17` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t17 : List Nat :=
  [3646954, 3647082, 2598511, 1785322, 842947, 5135555, 1803494, 2983142, 1957094, 2658624,
    465477, 4661836, 3062254, 3574216]
/-- Ordered certificate data `quadCut6r2x5_cuts_t18` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t18 : List Nat :=
  [2626880, 2692416, 623205, 2633029, 529834, 404642, 634018, 1447234, 3681440, 4730112, 529736,
    535880, 2755105, 166337, 2787886, 2806309, 1748524, 3311117, 2262434, 396384, 500832, 930083,
    3781221]
/-- Ordered certificate data `quadCut6r2x5_cuts_t19` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t19 : List Nat :=
  [2625128, 4793797, 3778149, 3548645, 2692417, 2725186, 3751237, 300514, 3778146, 697761, 264774,
    3212581, 895463, 461191]
/-- Ordered certificate data `quadCut6r2x5_cuts_t20` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t20 : List Nat := [2026982,2000463,1948134,964803,954947]
/-- Ordered certificate data `quadCut6r2x5_cuts_t21` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t21 : List Nat :=
  [2531618, 2597154, 558535, 2532647, 434697, 468192, 566496, 1515808, 3581154, 4629762, 434472,
    435496, 601282, 460994, 3717575, 964934, 2821508, 265828, 2887276, 1844780, 2359808, 2906503,
    2359821]
/-- Ordered certificate data `quadCut6r2x5_cuts_t22` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t22 : List Nat :=
  [3747273, 3747401, 2698830, 1722953, 3673704, 4593199, 4076146, 2916515, 1900707, 1926307,
    911555, 5171395, 2726178, 397799]
/-- Ordered certificate data `quadCut6r2x5_cuts_t23` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_t23 : List Nat :=
  [2525640, 4697703, 3714503, 3616327, 2662688, 2597156, 3751207, 3714496, 369216, 826949, 396837,
    167395, 798212, 3244359]

private theorem ok_t0 : validCell 20 30 moves L2 L3 5 0 quadCut6r2x5_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 20 30 moves L2 L3 5 1 quadCut6r2x5_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 20 30 moves L2 L3 5 2 quadCut6r2x5_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 20 30 moves L2 L3 5 3 quadCut6r2x5_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 20 30 moves L2 L3 5 4 quadCut6r2x5_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 20 30 moves L2 L3 5 5 quadCut6r2x5_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 20 30 moves L2 L3 5 6 quadCut6r2x5_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 20 30 moves L2 L3 5 7 quadCut6r2x5_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 20 30 moves L2 L3 5 8 quadCut6r2x5_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 20 30 moves L2 L3 5 9 quadCut6r2x5_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 20 30 moves L2 L3 5 10 quadCut6r2x5_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 20 30 moves L2 L3 5 11 quadCut6r2x5_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 20 30 moves L2 L3 5 12 quadCut6r2x5_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 20 30 moves L2 L3 5 13 quadCut6r2x5_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 20 30 moves L2 L3 5 14 quadCut6r2x5_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 20 30 moves L2 L3 5 15 quadCut6r2x5_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 20 30 moves L2 L3 5 16 quadCut6r2x5_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 20 30 moves L2 L3 5 17 quadCut6r2x5_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 20 30 moves L2 L3 5 18 quadCut6r2x5_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 20 30 moves L2 L3 5 19 quadCut6r2x5_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 20 30 moves L2 L3 5 20 quadCut6r2x5_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 20 30 moves L2 L3 5 21 quadCut6r2x5_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 20 30 moves L2 L3 5 22 quadCut6r2x5_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 20 30 moves L2 L3 5 23 quadCut6r2x5_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut6r2x5_cuts_r2_x5` for the quad cut6r2x5 case. -/
noncomputable def quadCut6r2x5_cuts_r2_x5 : List (List Nat) :=
  [quadCut6r2x5_cuts_t0, quadCut6r2x5_cuts_t1, quadCut6r2x5_cuts_t2, quadCut6r2x5_cuts_t3,
    quadCut6r2x5_cuts_t4, quadCut6r2x5_cuts_t5, quadCut6r2x5_cuts_t6, quadCut6r2x5_cuts_t7,
    quadCut6r2x5_cuts_t8, quadCut6r2x5_cuts_t9,
    quadCut6r2x5_cuts_t10, quadCut6r2x5_cuts_t11, quadCut6r2x5_cuts_t12, quadCut6r2x5_cuts_t13,
      quadCut6r2x5_cuts_t14, quadCut6r2x5_cuts_t15, quadCut6r2x5_cuts_t16, quadCut6r2x5_cuts_t17,
      quadCut6r2x5_cuts_t18,
    quadCut6r2x5_cuts_t19, quadCut6r2x5_cuts_t20, quadCut6r2x5_cuts_t21, quadCut6r2x5_cuts_t22,
      quadCut6r2x5_cuts_t23]

theorem cut_r2_x5 : validRepRound 20 30 moves L2 L3 5 quadCut6r2x5_cuts_r2_x5 = true := by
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
