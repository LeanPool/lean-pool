/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x8 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x8_cuts_t0` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t0 : List Nat :=
  [505378, 3705091, 526499, 66854, 1418561, 4827366, 528677, 526565, 526853]
/-- Ordered certificate data `quadCut1r1x8_cuts_t1` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t1 : List Nat :=
  [265607, 265609, 265508, 2668937, 2561382, 1507689, 2564491, 3717410, 4661641, 2561385]
/-- Ordered certificate data `quadCut1r1x8_cuts_t2` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t2 : List Nat := [3277327]
/-- Ordered certificate data `quadCut1r1x8_cuts_t3` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t3 : List Nat :=
  [168098, 168099, 4362563, 2265413, 1312040, 2262274, 1545314, 2603106, 2467331, 3679395, 303624,
    4728291, 463341, 1315105, 1315201, 2400641, 2400385, 3449220, 266532, 266628, 299396, 2396652,
    2427206, 3576334, 4658499, 3606050, 459874, 5712035, 4700323, 262472, 235841, 2597385, 528547,
    2130216, 2622727, 4456744]
/-- Ordered certificate data `quadCut1r1x8_cuts_t4` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t4 : List Nat :=
  [2366880, 1417504, 467104, 2398767, 533600, 566755, 640483, 2399520, 3613856, 2464290, 1546797,
    2464294, 2399264, 300064, 1385568, 3679297, 3679361, 2630081, 2633250, 2628134, 299431,
    2628006, 369696, 2733578, 98561, 2359553, 265473, 527617, 2629889, 2359848, 65864, 98632,
    3685633, 2197829, 2264613, 4495912, 1645102, 530989, 2630914, 4833702, 472544, 1553888,
    297056, 1517024, 468460, 432616, 1517029]
/-- Ordered certificate data `quadCut1r1x8_cuts_t5` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t5 : List Nat :=
  [427298, 5882912, 4832321, 201857, 5444833, 201956, 1317092, 1316068, 535843, 1585347, 2670883,
    2400552, 303656, 2630947, 4760867, 1578115, 534051, 2561056, 5706977, 596516, 2701868,
    2365664, 4823264, 638178, 3676580, 2701864, 2533639, 3581285, 2565481, 4633063, 2569707,
    399854, 3581317, 2565513, 2532747, 3614091, 2535648, 435496, 505288, 433608, 337192, 436520]
/-- Ordered certificate data `quadCut1r1x8_cuts_t6` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t6 : List Nat :=
  [404576, 3714275, 2459107, 470304, 2458121, 506144, 1385955, 567523, 2426211, 2702892, 202177,
    333249, 398785, 2431425, 2501057, 2431502, 201164, 202188, 3781057, 2265479, 2392578, 1671691,
    2392580, 3507297, 363617, 1417312, 3550273, 3550401, 2500865, 2500098, 2490884, 362853,
    2490724, 369761, 2264583, 4555278, 1475080, 4698468, 2502082, 393739, 607523, 1617191,
    1689891, 590281, 1617187, 568649, 364640]
/-- Ordered certificate data `quadCut1r1x8_cuts_t7` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t7 : List Nat :=
  [597474, 1585280, 3705953, 4292769, 5803169, 98497, 98501, 404992, 2502112, 4664800, 2568672,
    1445056, 1376453, 1379525, 402912, 2468334, 371214, 5748833, 5880897, 426502, 2668042, 638114,
    2424995, 4685987, 3539302, 2668046, 3747143, 3747239, 2665898, 2698666, 2665962, 3714541,
    4800805, 524584, 3753385, 2695621, 601582, 2703523, 641480, 369134, 598510, 591304]
/-- Ordered certificate data `quadCut1r1x8_cuts_t8` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t8 : List Nat :=
  [2196015, 3442979, 3709346, 2296290, 202024, 431400, 2529576, 2529640, 2529832, 1481257,
    3578411, 3578377, 2525641, 1484136, 3579337, 5801520, 3573194, 1574346, 1586634]
/-- Ordered certificate data `quadCut1r1x8_cuts_t9` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t9 : List Nat :=
  [1509804, 199181, 559629, 3344808, 1509800, 3475884, 3346952, 2560520, 2664973, 3606920,
    3344812, 330114, 199180, 2264355, 365862, 4658537, 4361769, 3509801]
/-- Ordered certificate data `quadCut1r1x8_cuts_t10` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t10 : List Nat :=
  [2299401, 3510752, 2228514, 3604834, 3736013, 98798, 2687470, 593390, 3736077, 2687502, 1638927,
    1650125, 3736111, 2691560, 5709360, 2688488, 1449352, 2694536, 1651080]
/-- Ordered certificate data `quadCut1r1x8_cuts_t11` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t11 : List Nat :=
  [2264544, 298468, 4754925, 5410319, 3446287, 1610090, 131627, 463403, 2228683, 1610187, 3412330,
    2564651, 3211822, 2656814, 3277162, 2658762, 266562, 131626]
/-- Ordered certificate data `quadCut1r1x8_cuts_t12` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t12 : List Nat := [3344937]
/-- Ordered certificate data `quadCut1r1x8_cuts_t13` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t13 : List Nat :=
  [1674304, 3785792, 2467360, 4599072, 559465, 1383918, 3550432, 371246, 100576, 100578, 2330050,
    4295040, 2197895, 2363780, 3738152, 4754816, 3710466, 564288, 5808352, 4834528, 1378625,
    2468161, 1378785, 2468033, 3516742, 330054, 362822, 330214, 3508553, 334284, 2497989, 2333166,
    4528622, 395488, 2730543, 33153]
/-- Ordered certificate data `quadCut1r1x8_cuts_t14` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t14 : List Nat :=
  [641538, 233956, 3609024, 397536, 4694180, 1418625, 397541, 397863, 395751]
/-- Ordered certificate data `quadCut1r1x8_cuts_t15` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t15 : List Nat :=
  [2669034, 2657700, 3713450, 1612269, 3717602, 4762090, 2657773, 333125, 333290, 333286]
/-- Ordered certificate data `quadCut1r1x8_cuts_t16` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t16 : List Nat :=
  [2720166, 1480100, 2733284, 1676708, 1684900, 5838349, 5478822, 269606, 1552514, 569474, 572546,
    1653890, 572610, 2296100, 2298404, 3510820, 3714602, 2664645, 2530598, 429350, 2195878,
    1644674, 1644738, 2693316, 1284646, 597542, 3715554, 4698564, 2704580, 605378, 4662532,
    200834, 1148232, 2196737, 2196801, 66625, 4326465, 133185, 100705, 301352, 2636001, 3278081]
/-- Ordered certificate data `quadCut1r1x8_cuts_t17` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t17 : List Nat :=
  [1149418, 462277, 298245, 5867841, 2296289, 2296292, 2164202, 626216, 198191, 2197829, 5868001,
    297445]
/-- Ordered certificate data `quadCut1r1x8_cuts_t18` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t18 : List Nat :=
  [499141, 4687012, 623780, 2593956, 627876, 638116, 2262532, 2524516, 427460, 3651012, 3612868,
    2668738, 2690145, 5343393, 1477795, 3516774, 4785636, 4818438, 2524356, 1480036, 4621670,
    497060, 4392066, 427202, 5670242, 4361741, 4358564, 167332, 2196996, 2557282, 465410, 1284612,
    3611170, 3736640, 2693184, 2693248, 5839042, 465446, 2603563, 492900, 499140, 2726018, 606564,
    2701670, 3750082, 2491746, 2738306, 3750084, 4798594, 2734210, 635405, 5637476, 602370,
    4786272, 4260033, 1649955, 2704809, 3748960, 2457665, 369024]
/-- Ordered certificate data `quadCut1r1x8_cuts_t19` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t19 : List Nat :=
  [2669104, 3707440, 5870091, 2734603, 1617441, 2458155, 2669089, 2658849, 460336, 2658817,
    3739081, 1215784, 1216905, 1215945]
/-- Ordered certificate data `quadCut1r1x8_cuts_t20` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t20 : List Nat :=
  [638182, 498918, 4824294, 3787014, 2694566, 2330150, 494822, 2723046, 597254, 623879, 2668674,
    2664644, 3576864, 1643744, 5411041, 3449252, 4627750, 2332198, 626022, 5410347, 167270,
    5442918, 5840290, 3742916, 4791716, 1641894, 4693540, 597122, 5472450, 5774758, 540203,
    2629026, 2661794, 630182, 2737677, 538050, 3716226, 2602178, 3703298, 557602, 1081894,
    3571810, 2530402, 5668994, 2523331, 623878, 557572, 2667940, 438694, 5813442, 2669762,
    2667716, 2588866, 2398273, 4624480, 2700384, 5443713, 1484256, 2569707, 337219]
/-- Ordered certificate data `quadCut1r1x8_cuts_t21` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t21 : List Nat :=
  [2669104, 2558512, 1517057, 2398733, 5737005, 2670125, 2669057, 2558465, 564784, 2558497,
    1215976, 2528744, 1149418, 1215982]
/-- Ordered certificate data `quadCut1r1x8_cuts_t22` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t22 : List Nat :=
  [1641830, 3751109, 2595172, 1543526, 1654118, 5672491, 637058, 1684674, 538818, 637122, 1687746,
    5276004, 329188, 3614220, 3612900, 2228710, 2163206, 3443206, 2299236, 595428, 2688484,
    3684642, 3617988, 4833542, 636034, 1081860, 1474690, 1474754, 3571908, 427524, 168353, 133185,
    5474369, 233537, 2332033, 2332097, 1283532, 65730, 4763078, 2666657, 3377601, 360942]
/-- Ordered certificate data `quadCut1r1x8_cuts_t23` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_t23 : List Nat :=
  [1216905, 2265479, 3379593, 2228513, 2228518, 5738881, 366023, 229897, 497166, 562439, 364839,
    5738785]

private theorem ok_t0 : validCell 18 20 moves L1 L2 8 0 quadCut1r1x8_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 8 1 quadCut1r1x8_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 8 2 quadCut1r1x8_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 8 3 quadCut1r1x8_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 8 4 quadCut1r1x8_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 8 5 quadCut1r1x8_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 8 6 quadCut1r1x8_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 8 7 quadCut1r1x8_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 8 8 quadCut1r1x8_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 8 9 quadCut1r1x8_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 8 10 quadCut1r1x8_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 8 11 quadCut1r1x8_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 8 12 quadCut1r1x8_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 8 13 quadCut1r1x8_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 8 14 quadCut1r1x8_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 8 15 quadCut1r1x8_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 8 16 quadCut1r1x8_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 8 17 quadCut1r1x8_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 8 18 quadCut1r1x8_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 8 19 quadCut1r1x8_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 8 20 quadCut1r1x8_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 8 21 quadCut1r1x8_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 8 22 quadCut1r1x8_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 8 23 quadCut1r1x8_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x8_cuts_r1_x8` for the quad cut1r1x8 case. -/
noncomputable def quadCut1r1x8_cuts_r1_x8 : List (List Nat) :=
  [quadCut1r1x8_cuts_t0, quadCut1r1x8_cuts_t1, quadCut1r1x8_cuts_t2, quadCut1r1x8_cuts_t3,
    quadCut1r1x8_cuts_t4, quadCut1r1x8_cuts_t5, quadCut1r1x8_cuts_t6, quadCut1r1x8_cuts_t7,
    quadCut1r1x8_cuts_t8, quadCut1r1x8_cuts_t9,
    quadCut1r1x8_cuts_t10, quadCut1r1x8_cuts_t11, quadCut1r1x8_cuts_t12, quadCut1r1x8_cuts_t13,
      quadCut1r1x8_cuts_t14, quadCut1r1x8_cuts_t15, quadCut1r1x8_cuts_t16, quadCut1r1x8_cuts_t17,
      quadCut1r1x8_cuts_t18,
    quadCut1r1x8_cuts_t19, quadCut1r1x8_cuts_t20, quadCut1r1x8_cuts_t21, quadCut1r1x8_cuts_t22,
      quadCut1r1x8_cuts_t23]

theorem cut_r1_x8 : validRepRound 18 20 moves L1 L2 8 quadCut1r1x8_cuts_r1_x8 = true := by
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
