/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x2 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x2_cuts_t0` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t0 : List Nat :=
  [2693415, 360576, 2694372, 368135, 500231, 503303, 3644901, 3742883, 2694629, 2366628, 269828,
    2694308, 229540, 2392294, 2299269, 202188, 199141, 1249765, 2295278, 3753320, 591205, 2164197,
    1606919, 465222, 1377666, 2295240, 2557453, 459279, 3736039, 2425359, 197890, 4830530,
    2533766, 1377762, 67046, 332035, 336360, 2431300, 1611264, 1214988, 2363938, 3770928, 2660417,
    3344833, 4393473, 1612289, 1612290, 2726402, 1689090, 198753, 2562145, 563297, 460931, 200835,
    506084, 167435, 2299393, 2723339]
/-- Ordered certificate data `quadCut1r1x2_cuts_t1` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t1 : List Nat := [2691557,99888,559494]
/-- Ordered certificate data `quadCut1r1x2_cuts_t2` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t2 : List Nat :=
  [3550528, 4561223, 393741, 2589197, 393642, 197066, 4325506, 461254, 4428034, 4821250, 3775810,
    1680904, 4828449, 1672706, 2392583, 633089, 2426242, 633352, 4817418, 2457895, 622921, 623113,
    1351176, 65954, 3244450, 98732, 2560493, 3605039, 1507885, 400865, 561282, 1419648, 2130310,
    2425222, 3474822, 3638662, 4767266, 1383816, 2722081, 3480962, 2163078, 1606020, 397806]
/-- Ordered certificate data `quadCut1r1x2_cuts_t3` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t3 : List Nat :=
  [2659782, 434406, 363980, 1410499, 1443267, 603333, 5406816, 557510, 1475009, 1606081, 1619393,
    393312, 2491488, 2655328, 2654656, 2666947, 1409473, 4765126, 562627, 559651, 2561472, 623040,
    622784, 557184, 557248, 2556352, 2669760, 2603456, 2670016, 557508, 2670022]
/-- Ordered certificate data `quadCut1r1x2_cuts_t4` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t4 : List Nat :=
  [4424931, 4424801, 232743, 2593025, 2468065, 4327681, 232809, 466347, 491912, 33154, 5375041,
    1182049, 2331041, 133537, 133544, 4589825, 4599041, 535905, 404865, 400746]
/-- Ordered certificate data `quadCut1r1x2_cuts_t5` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t5 : List Nat :=
  [2729517, 2730541, 2428455, 3474791, 4695533, 336993, 303553, 569440, 2622944, 5711392, 2394669,
    625197, 1582624, 4688296, 2558504, 2729507, 3244353, 3440961, 99655, 3244577, 2196010,
    2399553, 2425191, 5538209, 2392490, 3473835, 3245543, 5710880, 495082, 527681, 533825, 432586,
    3378497, 461353, 2563297, 531777, 572609, 4754627, 2657473, 3785952, 624098, 3246177, 396481,
    624995, 569376, 569441, 4799750, 3637800, 1608896, 623085, 98433, 2657377, 2329632, 604520,
    3710336]
/-- Ordered certificate data `quadCut1r1x2_cuts_t6` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t6 : List Nat :=
  [5473312, 165357, 5376449, 2722241, 2400417, 165349, 4424864, 558507, 629194, 235842, 4425793,
    1182113, 2164065, 133473, 133579, 4723137, 533825, 4728257, 402849, 525740]
/-- Ordered certificate data `quadCut1r1x2_cuts_t7` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t7 : List Nat :=
  [4828521, 2600448, 1453571, 4821451, 5811715, 2462219, 496139, 2600459, 2658830, 2497827,
    368672, 538720, 370945, 2364933, 3415461, 2597387, 4658304, 637057, 2561153, 3347969, 3651747,
    498978, 2265120, 529537, 496032, 538656, 538721, 4830660, 3774990, 1512579, 498025, 201921,
    3609632, 3310689, 570829, 3347841, 3512705, 234885, 2299404, 5609825, 2459009, 3512715,
    2365861, 2365867, 3380517, 5811297, 628105, 398721, 404865, 590216, 3310977, 561679, 2655393,
    394625, 3605827]
/-- Ordered certificate data `quadCut1r1x2_cuts_t8` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t8 : List Nat :=
  [3744099, 1656163, 2691363, 2691523, 598467, 3740105, 605641, 598475, 593252, 2229740, 3735908,
    1315107, 1646883, 1646953, 2363811, 3638694, 492998, 493005, 3346916, 4326893, 1642820,
    597354, 3718671, 5808513, 4760033, 1614316, 1312236, 433514, 2432362, 3735716, 4794730,
    265640, 2361508, 4527489, 328172, 333292, 502252, 4693504, 3312705, 499215, 494085, 231984,
    3410373, 1654313, 3718657, 4767201, 499201, 5578881]
/-- Ordered certificate data `quadCut1r1x2_cuts_t9` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t9 : List Nat :=
  [1385003, 631339, 624998, 636262, 3475818, 3781991, 1213926, 572870, 2532778, 1586667, 3582442,
    593027, 604291, 5879014, 2669031, 100546, 100646, 100838, 1318052, 2197957, 2738402, 603362,
    299527, 2524354, 591074, 623842, 624130, 3769863, 1685991, 462018, 562725, 531777, 559433,
    559466, 2532673, 1586497, 534857, 1377601, 530529, 197953, 1475905, 432449, 2569537, 1586273,
    1586465, 1475681, 1480833, 2294913, 4785671, 3572801, 1475682, 623714, 197857, 2720995,
    1246436, 2721283, 3787271, 3573281, 5735617, 2595046, 504257, 504262, 3715566, 5407937,
    2294977, 3704001, 497857, 563393, 572609, 562657, 505089, 3447107, 3245571, 1475779, 1281187]
/-- Ordered certificate data `quadCut1r1x2_cuts_t10` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t10 : List Nat :=
  [3211558, 431526, 427436, 333259, 3578086, 3377481, 1476998, 3578278, 2360748, 4628908, 1383753,
    591276, 3783209, 4663585, 5712193, 1517897, 2427232, 3582368, 2525664, 636392, 436480, 436648,
    1378784, 1485280, 1485293, 630020, 3775844, 630120, 4426089, 2525440, 2525672, 1521056,
    2429158, 4459841, 265545, 268617, 631113, 4818467, 3312705, 624169, 627239, 132656, 3477767,
    1685007, 5880097, 3783201, 624161, 4530369]
/-- Ordered certificate data `quadCut1r1x2_cuts_t11` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t11 : List Nat :=
  [4799652, 496036, 605604, 3751333, 3412396, 1651113, 431296, 570560, 3747211, 2695561, 637188,
    1281316, 1384973, 502285, 168420, 462343, 562306, 363045, 2668837, 1621285, 2694274, 433314,
    498850, 2602146, 499234, 3644965, 603298, 2265351, 1377510, 168066, 168228, 5872769, 2719908,
    639233, 639236, 3684648, 4426881, 2326657, 458881, 622721, 3611777, 637057, 462113, 641473,
    394625, 463276, 463340, 2698625, 1651073, 401900, 1318273, 393248, 229761, 590209, 1645953,
    2704769, 1650720, 1651169, 1645600, 1638593, 2326721, 4628005, 498752, 1645632, 3742785,
    2596000, 229537, 1278149, 3743233, 2596384, 3651109, 3506560, 1213664, 3380768, 1645696]
/-- Ordered certificate data `quadCut1r1x2_cuts_t12` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t12 : List Nat :=
  [530827, 530987, 2726443, 3679619, 4489605, 197000, 3638658, 2398693, 2464293, 1410606, 1551918,
    498223, 4695521, 498156, 1547810, 4692524, 500270, 2366786, 500161, 4688322, 5309890, 561412,
    5441730, 3709449, 2656617, 1612299, 201058, 3347810, 202090, 525601, 1352003, 2298180,
    2332996, 2365764, 3415364, 3775812, 4831746, 526632, 460994, 1513798, 2593249, 1312202,
    3409218]
/-- Ordered certificate data `quadCut1r1x2_cuts_t13` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t13 : List Nat :=
  [600228, 603364, 1350912, 1580288, 2559236, 300360, 4394080, 465156, 1513729, 1644801, 1652993,
    530528, 3677280, 3611744, 2636032, 2562307, 1349889, 5847300, 462080, 463360, 2657539, 497923,
    497795, 465027, 2734211, 465091, 2660611, 2734339, 2737411, 2734340, 465158]
/-- Ordered certificate data `quadCut1r1x2_cuts_t14` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t14 : List Nat :=
  [2524357, 197862, 3572960, 2524390, 2524455, 633381, 2426086, 329254, 301251, 3769639, 296485,
    632357, 2523621, 2330919, 433575, 2463908, 1318178, 233764, 2695492, 2195783, 98632, 1318210,
    5848450, 1514949, 2326984, 229826, 3578149, 2365993, 2661931, 563753, 557444, 2569677,
    2326824, 131367, 1114407, 264640, 336329, 2359686, 1510947, 1183274, 2427394, 2593328, 65728,
    2555969, 3277057, 131104, 458784, 2654240, 561344, 5374497, 1507873, 1507874, 2589218,
    1554978, 640197, 2594349, 2196001, 167469]
/-- Ordered certificate data `quadCut1r1x2_cuts_t15` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t15 : List Nat := [2525479,235056,463172]
/-- Ordered certificate data `quadCut1r1x2_cuts_t16` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t16 : List Nat :=
  [603521, 434401, 3277292, 628096, 5870092, 630240, 3314188, 1520107]
/-- Ordered certificate data `quadCut1r1x2_cuts_t17` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t17 : List Nat :=
  [2698731, 2531720, 434600, 434604, 3311877, 3410312, 2531712, 3710210, 301410, 4525319, 4525544,
    564514, 498951, 506119, 3640647, 4758754, 3706183, 5807650, 560679, 564775, 1311272, 4361704,
    2196008, 4527592, 3477039, 464168, 1283330, 5737959, 5749223, 2599400, 1611266, 3479048,
    234978, 3444199, 3614183, 234984, 3448296, 2264615, 3481064, 331303, 3313192, 4700387,
    2264327, 2330088, 462375, 469543, 331304, 3608111, 3615279, 2533699, 502083, 572967, 2592298,
    2432554, 2596394, 502088, 5749219, 2592234, 499239, 3644968, 502250, 436675, 433610, 2533859,
    2599395, 3618275, 3651043, 2330090, 3575274, 2432490, 433642, 2596330, 2533866, 433646,
    436718, 2563562, 472554, 4700650, 2734309, 593379, 5836266, 1653857, 593217, 1552929, 2592291,
    1448321]
/-- Ordered certificate data `quadCut1r1x2_cuts_t18` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t18 : List Nat :=
  [3413376, 4461856, 4626720, 4626816, 4626825, 3577216, 330021, 537984, 2434506, 5580235,
    4531691, 2434497, 5744065, 2434369, 2434410, 2395585, 1347019, 2603561, 333326, 1381832,
    2328834, 2559394, 560547, 557484, 462338, 560643, 462349, 560653, 2228779, 560419, 99786,
    1346914, 2231851, 534912, 530816, 4757897, 1619337, 1609033, 1619238, 2533760, 437632,
    1479744, 1480066, 333184]
/-- Ordered certificate data `quadCut1r1x2_cuts_t19` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t19 : List Nat :=
  [3512704, 303267, 1378858, 2361728, 3716420, 5801387, 197860, 558500, 2393447, 1615207, 3716516,
    2660679, 2655594, 2331937, 3379683, 1315299, 2332131, 4464099, 1315301, 2265577, 2331113,
    3380713, 1346755, 2461056, 3612165, 1639904, 3375587, 230464, 2563235, 230880, 296162, 566498,
    566690, 566695, 2655786, 563627, 2297216, 563584, 568844, 1246592, 361856, 199872, 5709221]
/-- Ordered certificate data `quadCut1r1x2_cuts_t20` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t20 : List Nat :=
  [3476803, 3738947, 602435, 266727, 4784451, 4784611, 4784618, 4525539, 2462977, 1414568,
    2466049, 2466177, 3514760, 4563368, 2466220, 5876993, 5611945, 2737679, 265768, 1314248,
    2229698, 465258, 2296333, 464224, 2659682, 464352, 464416, 562722, 464427, 562731, 1414562,
    2263565, 234888, 4653546, 1653226, 1512940, 1653220, 401731, 393539, 1641570, 1641794, 599363,
    265539, 2695491]
/-- Ordered certificate data `quadCut1r1x2_cuts_t21` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t21 : List Nat :=
  [1315340, 2429251, 370912, 3440963, 3750278, 5709227, 2465189, 1519013, 3750246, 2556293,
    466278, 229573, 2196961, 3212576, 2196768, 4523296, 1378592, 1378599, 2164201, 2196969,
    3246569, 1414272, 2397507, 3704359, 1482019, 3343648, 230498, 2655456, 230691, 2563500,
    367778, 470178, 470370, 470373, 2563596, 459179, 2261315, 459075, 468522, 163971, 1278275,
    302403, 5801319]
/-- Ordered certificate data `quadCut1r1x2_cuts_t22` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t22 : List Nat :=
  [600225, 603457, 2296137, 494915, 5737002, 492835, 3246634, 1622441]
/-- Ordered certificate data `quadCut1r1x2_cuts_t23` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_t23 : List Nat :=
  [2532777, 2697674, 2697539, 3280327, 2429386, 600426, 600523, 460258, 4462021, 4462025, 360866,
    3605954, 562693, 2669797, 431392, 5674377, 1684512, 431489, 2725376, 1688065, 3708425,
    1573185, 3773829, 624069, 640453, 4654242, 3609989, 5703170, 460293, 464389, 1382926, 4361673,
    2299406, 4459977, 3413513, 560622, 5870885, 5883173, 1148354, 3776969, 1510946, 3411502,
    99618, 3511589, 3714341, 99785, 2459081, 2264581, 2360777, 267781, 3313166, 4834464, 2264517,
    3311049, 565765, 3711497, 267790, 2695552, 631168, 637445, 2360844, 2721292, 2725388, 5883168,
    3773833, 631244, 624133, 3769870, 631177, 598272, 2695456, 2728224, 3753248, 3787040, 591144,
    598312, 591240, 3310985, 2360713, 591241, 3769737, 2692489, 2695561, 3704201, 607625, 4834697]

private theorem ok_t0 : validCell 18 20 moves L1 L2 2 0 quadCut1r1x2_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 2 1 quadCut1r1x2_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 2 2 quadCut1r1x2_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 2 3 quadCut1r1x2_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 2 4 quadCut1r1x2_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 2 5 quadCut1r1x2_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 2 6 quadCut1r1x2_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 2 7 quadCut1r1x2_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 2 8 quadCut1r1x2_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 2 9 quadCut1r1x2_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 2 10 quadCut1r1x2_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 2 11 quadCut1r1x2_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 2 12 quadCut1r1x2_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 2 13 quadCut1r1x2_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 2 14 quadCut1r1x2_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 2 15 quadCut1r1x2_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 2 16 quadCut1r1x2_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 2 17 quadCut1r1x2_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 2 18 quadCut1r1x2_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 2 19 quadCut1r1x2_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 2 20 quadCut1r1x2_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 2 21 quadCut1r1x2_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 2 22 quadCut1r1x2_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 2 23 quadCut1r1x2_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x2_cuts_r1_x2` for the quad cut1r1x2 case. -/
noncomputable def quadCut1r1x2_cuts_r1_x2 : List (List Nat) :=
  [quadCut1r1x2_cuts_t0, quadCut1r1x2_cuts_t1, quadCut1r1x2_cuts_t2, quadCut1r1x2_cuts_t3,
    quadCut1r1x2_cuts_t4, quadCut1r1x2_cuts_t5, quadCut1r1x2_cuts_t6, quadCut1r1x2_cuts_t7,
    quadCut1r1x2_cuts_t8, quadCut1r1x2_cuts_t9,
    quadCut1r1x2_cuts_t10, quadCut1r1x2_cuts_t11, quadCut1r1x2_cuts_t12, quadCut1r1x2_cuts_t13,
      quadCut1r1x2_cuts_t14, quadCut1r1x2_cuts_t15, quadCut1r1x2_cuts_t16, quadCut1r1x2_cuts_t17,
      quadCut1r1x2_cuts_t18,
    quadCut1r1x2_cuts_t19, quadCut1r1x2_cuts_t20, quadCut1r1x2_cuts_t21, quadCut1r1x2_cuts_t22,
      quadCut1r1x2_cuts_t23]

theorem cut_r1_x2 : validRepRound 18 20 moves L1 L2 2 quadCut1r1x2_cuts_r1_x2 = true := by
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
