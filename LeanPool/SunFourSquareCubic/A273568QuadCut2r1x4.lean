/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x4 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x4_cuts_t0` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t0 : List Nat :=
  [528809, 2598373, 3716449, 2699657, 2691401, 4952490, 2535852, 2772260, 367077, 667114, 432609,
    2598370, 367073, 530921, 1351107, 2792899, 667143, 4490663, 1822850, 495077, 296394, 332201,
    403881, 3445161, 437574, 1639850, 4924736, 328237, 591338, 3787301, 591402, 2738338, 689712,
    636065, 1687714, 3777697, 2393504, 623149, 4227498, 599361, 603457, 2733473, 503265]
/-- Ordered certificate data `quadCut2r1x4_cuts_t1` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t1 : List Nat :=
  [2628129, 694817, 705057, 2864615, 301088, 200992, 764230, 4699617, 1519051, 1519115, 3677474,
    531810, 2628969, 1619234, 1622306, 738827, 2429352, 2196544, 3605005, 2626755, 398530, 400578,
    569638, 2527528, 403878, 531881, 2634153, 2425381, 1485350, 3378340, 2425390, 598309, 531747,
    535014, 2727206, 4631014, 1573353, 524847, 426473, 2628033]
/-- Ordered certificate data `quadCut2r1x4_cuts_t2` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t2 : List Nat :=
  [2328033, 236001, 661985, 663009, 3812579, 668897, 2569575, 2569707, 2590177, 1718599, 4863329,
    669031, 506343, 2569703, 694727, 675043, 1723779, 675207, 2463971, 1649924, 465376, 503264,
    506336, 2600288, 3544482, 735680, 2822601, 468288]
/-- Ordered certificate data `quadCut2r1x4_cuts_t3` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t3 : List Nat :=
  [2697666, 600517, 2697765, 600622, 535781, 665861, 674181, 697893, 3680453, 2295079, 1451557,
    1585701, 767433, 2802914, 2667970, 765385, 3706315, 2854347, 6014178, 2872546, 1486242,
    3714466, 2667938, 2864578, 437709, 1816013, 2596267, 5842474, 2625061, 2631203, 2630819,
    2630816, 2631200, 2566696, 3811490, 665858, 604716, 1376418, 604620, 3448357, 335397, 532005,
    3743269, 296485, 4523557, 4720165, 4785701, 2434208, 534688, 1654947, 1722531, 299556, 533952,
    3679685, 3817925, 1577518, 2631214, 533602, 533666, 2565666, 534050, 529923, 599587, 2703907,
    460320, 468064, 599203, 336928, 1582241, 1615009, 1622177, 2434593, 1582625, 5777953, 664672,
    566757, 3745253, 573925, 3752421, 607717, 1654945, 770533]
/-- Ordered certificate data `quadCut2r1x4_cuts_t4` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t4 : List Nat :=
  [1651081, 594478, 4719010, 198884, 264516, 297287, 636365, 537960, 661827, 697505, 2803205,
    3916962, 772453, 529835, 759307, 1586437, 537957, 606565, 431531, 603563, 524353, 524705,
    540138, 1575402, 494058, 2526597, 569898]
/-- Ordered certificate data `quadCut2r1x4_cuts_t5` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t5 : List Nat :=
  [539176, 1577512, 134370, 33187, 1245216, 1588769, 1245440, 2294017, 5767425, 2627841, 1474981,
    1586597, 500268]
/-- Ordered certificate data `quadCut2r1x4_cuts_t6` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t6 : List Nat :=
  [1081899, 3839395, 1742307, 693741, 599362, 697762, 2787746, 1718498, 2838063]
/-- Ordered certificate data `quadCut2r1x4_cuts_t7` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t7 : List Nat :=
  [3885377, 32929, 599137, 526727, 526887, 5769772, 689539, 429411, 434635, 1213827, 1447299,
    1246602, 4528516, 1747364, 168364, 3477932, 333228, 693443, 1246596, 4954434, 2668037]
/-- Ordered certificate data `quadCut2r1x4_cuts_t8` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t8 : List Nat :=
  [2362496, 3871236, 467072, 2824708, 461952, 199876, 723268, 769450, 302437, 499045, 302441,
    3743269, 229602, 561440, 4428071, 695586, 4464161, 725418, 529505, 4756609, 3212419, 1606787,
    558404, 492868, 5342339, 1772804, 776520, 2873768, 776618, 496042, 2819498, 2819530, 741837,
    267620, 537990, 1586561, 532871]
/-- Ordered certificate data `quadCut2r1x4_cuts_t9` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t9 : List Nat :=
  [2565414, 298278, 360960, 3342850, 1418754, 3342530, 2736422, 2667814, 1638688, 762246, 4227170,
    641349, 264417, 265441, 264513, 264519, 5508385, 1581441, 1687937]
/-- Ordered certificate data `quadCut2r1x4_cuts_t10` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t10 : List Nat :=
  [229538, 603563, 438754, 4896226, 3550700, 2392579, 699884, 2858533, 2629166, 466209, 335393,
    335406, 663046, 3885480, 2785774, 736584, 2830688, 2830592, 733544, 397792, 399852, 197098,
    334304, 629226, 1743341, 729579, 2839015, 3870183, 4817386, 4394473]
/-- Ordered certificate data `quadCut2r1x4_cuts_t11` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t11 : List Nat :=
  [591041, 606533, 3548709, 2634277, 4721191, 5882181, 3787077, 2732421, 635274, 1647777, 2703520,
    494944, 589986, 2360706, 4728354, 3679685, 2631214, 3883333, 2634117, 2634284, 533954,
    3810757, 3818021, 3745317, 3752485, 540074, 3646821, 2756928, 672069, 672298, 299552, 528933,
    2860581, 2867749, 2632238, 763040, 303653, 533029, 1810981, 299168, 668996, 668005, 1213987,
    661038, 4792709, 2869635, 2859553, 4792482, 4596097, 1778213, 2498949, 762402, 2360876,
    2130018, 2490531, 3748229, 2852387, 4948515, 2490465, 4948513, 3179043, 2393637, 2623013,
    1771045, 528741, 4723243, 2630817, 2631201, 1813026, 1450504, 5711392, 2827808, 735776,
    2865696, 763425, 2557475, 2393251, 2393635, 468515, 2860586, 2467333, 533857, 3679589,
    2631211]
/-- Ordered certificate data `quadCut2r1x4_cuts_t12` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t12 : List Nat :=
  [5646631, 567585, 403745, 201033, 4653219, 2556000, 2556064, 4800832, 602464, 2621760, 3735872,
    524611, 2752841, 596387, 2595237, 2822697, 2822473, 723240, 395624, 3751274, 3717344, 3753280,
    1519712, 3702880, 3717216, 3702944, 1605795, 1620131, 2668771, 3717349, 471072, 462049,
    471137, 2559203, 1609159, 5981447, 1343648, 2531649, 3612993, 2635905, 2569537, 467268,
    3735715, 3750051, 590147, 607559]
/-- Ordered certificate data `quadCut2r1x4_cuts_t13` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t13 : List Nat :=
  [2658594, 3548585, 2499873, 2392481, 2500001, 1806562, 3278242, 2359722, 2359723, 3544194,
    758914, 2564417, 1450409, 370081, 2834560, 499242, 491845, 524613, 461129]
/-- Ordered certificate data `quadCut2r1x4_cuts_t14` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t14 : List Nat :=
  [4793898, 2701674, 3447210, 3443245, 335174, 400710, 403782, 758946, 168450, 2528448, 758914,
    4493869, 297384, 493992, 1549736, 4793897, 3750211, 1653990, 2701638, 605543, 333187, 560423,
    328163, 666087, 567779]
/-- Ordered certificate data `quadCut2r1x4_cuts_t15` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t15 : List Nat :=
  [2493733, 435619, 2500141, 432549, 2529444, 432548, 3572172, 2431495, 758944, 464324, 1578436,
    3913892, 168428, 428546, 1182223, 2265575, 2429447, 3544556, 2796039, 2790887, 3818786]
/-- Ordered certificate data `quadCut2r1x4_cuts_t16` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t16 : List Nat :=
  [2162918, 3212551, 1617158, 1790468, 559366, 1180038, 2228615, 133511, 558343, 3343650, 460194,
    3703013, 2130149, 361765, 1704327, 559591, 558309, 657895, 673255, 2852258, 2590020, 2590884,
    559589, 5638275, 65696, 557216, 559264, 2599236, 494920, 65698, 66053, 1639653, 2664610,
    2655790, 2670126, 2656802, 500270, 403586, 3920194, 557541, 4936170, 2393549, 2852301,
    3909069, 598570, 1115694, 2721325]
/-- Ordered certificate data `quadCut2r1x4_cuts_t17` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t17 : List Nat :=
  [230945, 568773, 269666, 636960, 758948, 762181, 598378, 571847]
/-- Ordered certificate data `quadCut2r1x4_cuts_t18` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t18 : List Nat :=
  [460321, 2524716, 708071, 757156, 641476, 604676, 705986, 4763936]
/-- Ordered certificate data `quadCut2r1x4_cuts_t19` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t19 : List Nat :=
  [1409478, 771527, 590278, 557543, 2392556, 557550, 607691, 566763, 691429, 267557, 760168,
    659950]
/-- Ordered certificate data `quadCut2r1x4_cuts_t20` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t20 : List Nat :=
  [434668, 776681, 3877289, 3681770, 3344675, 295239, 1811783, 2703685, 1748261, 1738849, 1739041,
    666023, 4531591, 1811911, 1442211, 400713, 2497961, 5477666, 693538, 235042, 693794, 695842,
    400931, 235049, 400941, 4661803, 708141, 5714477, 2732589, 5842149, 395713, 657826, 664999,
    2699690, 607488]
/-- Ordered certificate data `quadCut2r1x4_cuts_t21` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t21 : List Nat :=
  [1376642, 1485186, 1485282, 1616354, 2668002, 6010343, 1485292, 530977, 328074, 328002, 2860449,
    770273, 3550401, 757824, 1588650, 1581482]
/-- Ordered certificate data `quadCut2r1x4_cuts_t22` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t22 : List Nat :=
  [776675, 776419, 426530, 633222, 198979, 657735, 2296099, 2860130, 640385, 33090, 5580261,
    3546210, 1580489, 2753955, 265445, 2726977, 772618, 3785156, 1650786, 1716642, 663042, 394755,
    2754061, 4428290, 5840386, 591363, 662626, 5509638, 674306, 1284419, 333292, 1245442, 5876204,
    1513801]
/-- Ordered certificate data `quadCut2r1x4_cuts_t23` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_t23 : List Nat :=
  [2821607, 526663, 2624935, 2828610, 567618, 500897, 593251, 3513706, 721314, 2832845, 1514957,
    1310881, 262306]

private theorem ok_t0 : validCell 18 24 moves L1 L2 4 0 quadCut2r1x4_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 4 1 quadCut2r1x4_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 4 2 quadCut2r1x4_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 4 3 quadCut2r1x4_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 4 4 quadCut2r1x4_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 4 5 quadCut2r1x4_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 4 6 quadCut2r1x4_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 4 7 quadCut2r1x4_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 4 8 quadCut2r1x4_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 4 9 quadCut2r1x4_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 4 10 quadCut2r1x4_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 4 11 quadCut2r1x4_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 4 12 quadCut2r1x4_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 4 13 quadCut2r1x4_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 4 14 quadCut2r1x4_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 4 15 quadCut2r1x4_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 4 16 quadCut2r1x4_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 4 17 quadCut2r1x4_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 4 18 quadCut2r1x4_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 4 19 quadCut2r1x4_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 4 20 quadCut2r1x4_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 4 21 quadCut2r1x4_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 4 22 quadCut2r1x4_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 4 23 quadCut2r1x4_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x4_cuts_r1_x4` for the quad cut2r1x4 case. -/
noncomputable def quadCut2r1x4_cuts_r1_x4 : List (List Nat) :=
  [quadCut2r1x4_cuts_t0, quadCut2r1x4_cuts_t1, quadCut2r1x4_cuts_t2, quadCut2r1x4_cuts_t3,
    quadCut2r1x4_cuts_t4, quadCut2r1x4_cuts_t5, quadCut2r1x4_cuts_t6, quadCut2r1x4_cuts_t7,
    quadCut2r1x4_cuts_t8, quadCut2r1x4_cuts_t9,
    quadCut2r1x4_cuts_t10, quadCut2r1x4_cuts_t11, quadCut2r1x4_cuts_t12, quadCut2r1x4_cuts_t13,
      quadCut2r1x4_cuts_t14, quadCut2r1x4_cuts_t15, quadCut2r1x4_cuts_t16, quadCut2r1x4_cuts_t17,
      quadCut2r1x4_cuts_t18,
    quadCut2r1x4_cuts_t19, quadCut2r1x4_cuts_t20, quadCut2r1x4_cuts_t21, quadCut2r1x4_cuts_t22,
      quadCut2r1x4_cuts_t23]

theorem cut_r1_x4 : validRepRound 18 24 moves L1 L2 4 quadCut2r1x4_cuts_r1_x4 = true := by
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
