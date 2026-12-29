/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x10 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x10_cuts_t0` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t0 : List Nat :=
  [2464304, 5806628, 367140, 5811748, 2534957, 634413, 2534950]
/-- Ordered certificate data `quadCut1r1x10_cuts_t1` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t1 : List Nat :=
  [1685828, 637386, 630308, 2561478, 99392, 459206, 2636004, 2723044, 626212, 3771943, 628768,
    435681, 1216013, 1312230, 2658500, 3477701, 604192, 99810, 459872]
/-- Ordered certificate data `quadCut1r1x10_cuts_t2` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t2 : List Nat :=
  [2688558, 2164270, 1317354, 563690, 565738, 2721327, 1148365, 1246669, 1248717, 1672584,
    1672744, 1574280, 1672520, 1672586, 1672746, 396848, 3672617, 2722144, 2728290, 494057,
    625131, 2530624, 230794]
/-- Ordered certificate data `quadCut1r1x10_cuts_t3` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t3 : List Nat :=
  [2296362, 1610278, 1614374, 2726214, 2726438, 3707206, 2394666, 2722346, 67114, 2393411,
    2393635, 2393642, 1606982, 623942, 639526, 573766, 2229798, 559659, 559657, 2295331, 198188,
    5506600, 2721320, 1679912, 1574440, 1688104, 263727]
/-- Ordered certificate data `quadCut1r1x10_cuts_t4` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t4 : List Nat :=
  [2738307, 4827300, 5712196, 2736675, 2738724, 1674789, 2738727, 2630184, 469314, 3746116,
    3615114, 636066, 469378, 624162, 4794499, 4523555, 4720163, 4785699, 4827690, 2430499,
    2692643, 1283621, 4824613, 2721323, 595492, 604452, 633092, 4830469, 534856, 633160, 3785032,
    631336, 633093, 3605863, 2533768, 4827681, 1383983, 5878947, 5670243, 432483, 4823585,
    4818467, 636387, 636389, 196869, 3510788, 3510791, 568640, 3782050, 639398, 427563, 2297323,
    2590056, 369158, 3709416, 268776, 1443173, 2228321, 4328643, 2563235, 2327715, 459939,
    2393443, 3408195, 268545, 268769, 3702945, 5505187, 360611, 368803, 3605034, 262469, 464422,
    4460867, 2265648, 3543585, 3543587, 2228737, 3277315, 639522, 539118, 634977, 2728259, 604646]
/-- Ordered certificate data `quadCut1r1x10_cuts_t5` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t5 : List Nat := [1148462,4661606,467298,467394,535745,459297]
/-- Ordered certificate data `quadCut1r1x10_cuts_t6` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t6 : List Nat :=
  [641571, 1380677, 2724165, 2722341, 640323, 3773795, 3786850, 3773603, 2738499, 2725221,
    2688547, 628259, 628261, 641578, 628267, 4555205, 568773, 4768005, 2529543, 2529703, 2529704,
    3515914, 5443943, 1608934, 3346695, 2497004, 1481826, 230563, 499075, 496738, 1447394,
    4588706, 3638434, 1552546, 2589893, 2261349, 3506533, 365925, 3413155, 267619, 267360, 267616,
    2466144, 366027, 2564193, 1384874]
/-- Ordered certificate data `quadCut1r1x10_cuts_t7` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t7 : List Nat :=
  [233930, 559616, 2656448, 2394306, 635176, 2663750, 428512, 526598, 2296136, 297286, 295362,
    3344647, 3347816, 4358699, 4393190, 526566, 4719143, 4724264, 573702, 2660614, 200963,
    3409158, 201187, 530923, 268808, 268815, 3347944, 1316328, 401894, 5806568, 2662888, 2299371,
    558342, 558470, 563592, 201196, 561644, 563692, 2666988, 368998, 2499083, 3540523, 5636656,
    364738, 1315174, 1183142, 2400779, 5505549, 2464098, 1248674, 295428, 266602, 262662, 2655490,
    3509538, 4560162, 1316360, 1316367, 3511817, 298409, 370185, 1418763, 3449194]
/-- Ordered certificate data `quadCut1r1x10_cuts_t8` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t8 : List Nat :=
  [3576064, 4830464, 538088, 402854, 404902, 535814, 1643877, 3740101]
/-- Ordered certificate data `quadCut1r1x10_cuts_t9` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t9 : List Nat := [506342]
/-- Ordered certificate data `quadCut1r1x10_cuts_t10` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t10 : List Nat := [2722346,572907,403652]
/-- Ordered certificate data `quadCut1r1x10_cuts_t11` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t11 : List Nat :=
  [5511522, 3409314, 3414434, 268715, 268834, 268843, 268845, 3348011, 66946, 2295211, 2464162,
    2464290, 4561453, 4430381, 2697408, 2694692, 1416749, 4789803, 165410, 5275970, 2466210,
    1284450, 2662957, 229698, 230722, 230762, 1284642, 1613349, 2333227, 361898, 1410475, 4758061,
    2666029, 1280453, 5603885, 2465326, 4227490, 4391330, 269867, 1344642, 1573192, 530760,
    1474920, 5439850, 301474, 5773805, 2733312, 4391339, 3342818, 3342827, 3342829, 4753765,
    5802146, 3344866, 200173, 2699808, 2498084, 602660, 2697760, 404000, 397707, 597120, 2637225,
    3705381, 567845, 263594, 3474858, 4227498, 3473834, 2458026, 3516906, 1606125, 3480045,
    3709421, 3516909, 2665965, 568879, 33258, 4227565, 198125, 3704301, 1606187, 371177, 1606123,
    2665963, 597188]
/-- Ordered certificate data `quadCut1r1x10_cuts_t12` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t12 : List Nat :=
  [3673186, 5835874, 5849186, 3678338, 3752066, 3752067, 606755, 606756, 559461, 1248451, 4391235,
    4727330, 5477925, 267819, 1573411, 494657, 3643489, 1588322, 4689249, 494946, 5544033,
    2557253, 267593, 4754785, 2662757, 4558018, 1248582, 368994, 365925, 568677, 336234, 3514914,
    1376803, 2261541, 360997, 366123, 2433579, 369195, 571553, 1612097, 557381, 265506, 265577,
    264552, 369000, 2733217, 2721954, 2726209, 362850, 1673573, 5874026, 1681956, 5883429,
    1679914, 1679915, 3476835, 632963, 2431233, 625990, 1673762, 2722341, 1673771, 100709, 535076,
    2656805, 559659, 632995, 426441, 2719907, 5865797, 4620451, 4653219, 426403, 3244458, 229827,
    4620739, 1475021, 4798627, 4653379, 598537, 472225, 2687139, 4666531, 2687267, 3735845,
    468165, 4666565, 3411238, 597283, 597443, 4798917, 604608, 2525742, 5770754, 3716613, 3716619,
    1585250, 1622529, 495074, 2196545, 459937, 2595107, 4694377, 4692257, 527682, 529962, 134209,
    397377, 2494561, 397410, 602403, 2231618, 504161, 132609, 2691619, 4362794, 2262575, 132656,
    1585217, 2625633, 2633825, 132611, 504097, 4657475, 266569, 401769, 4698473, 3748289, 1653190,
    134339]
/-- Ordered certificate data `quadCut1r1x10_cuts_t13` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t13 : List Nat :=
  [426114, 2562241, 604353, 5770498, 2329953, 2559329, 466278, 2495684, 1216704, 437634, 3575938]
/-- Ordered certificate data `quadCut1r1x10_cuts_t14` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t14 : List Nat :=
  [2630818, 5834275, 100706, 264546, 2332995, 2694499, 3645922, 3415531, 3178851, 2662757, 492707,
    3738978, 2327909, 2360677, 5869797, 5375268, 2262308, 168228, 132452, 132457, 2655616,
    2622592, 430631, 2495684, 3540196, 5640422, 3785063, 528903, 528905, 2699587, 3584394,
    4797763, 5879171, 3742818, 3642627, 4789410, 2687301, 234594, 2528354, 1643618, 589987,
    1643683, 2602179, 1653955, 590021, 426307, 590147, 4789602, 492966, 596230, 434339, 1515683,
    3409059, 1311075, 1312099, 2327715, 2327843, 2327907, 2327913, 1639785, 1645929, 3375459,
    2360482, 233795, 364899]
/-- Ordered certificate data `quadCut1r1x10_cuts_t15` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t15 : List Nat :=
  [1382794, 3713418, 1547459, 2633186, 2364906, 361958, 2659818, 2460866, 2297222, 334216,
    4294946, 3771782, 3246274, 558208, 558240, 558244, 2655680, 558533, 2655744, 558596, 558597,
    1213568, 558372, 1574112, 525600, 1574183, 2502018, 3509638, 3542406, 2502022, 3545516,
    2297256, 2297260, 2493868, 1541636, 1621508, 365034, 2332138, 2366954, 470342, 470502,
    2567658, 2701760, 506342]
/-- Ordered certificate data `quadCut1r1x10_cuts_t16` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t16 : List Nat := [337314]
/-- Ordered certificate data `quadCut1r1x10_cuts_t17` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t17 : List Nat := [5880032,628998,471264,2722016]
/-- Ordered certificate data `quadCut1r1x10_cuts_t18` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t18 : List Nat :=
  [560552, 1583527, 2361640, 262440, 393544, 98600, 265641, 4700355, 506342]
/-- Ordered certificate data `quadCut1r1x10_cuts_t19` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t19 : List Nat := [167174,471460,2636196,202049,538852,539047]
/-- Ordered certificate data `quadCut1r1x10_cuts_t20` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t20 : List Nat :=
  [3775816, 2730312, 3245378, 4556066, 525377, 2196803, 2623816, 5575843, 531778, 2736456,
    3678534, 1548609, 3279334, 4722883, 1577283, 2637162, 4626625, 3574246, 535909, 3671398,
    3279331, 2262506, 2589985, 1378659, 5376195, 330219, 4720998, 66918]
/-- Ordered certificate data `quadCut1r1x10_cuts_t21` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t21 : List Nat :=
  [3482850, 3582178, 2697602, 2392290, 2630882, 1452359, 462283, 5781963, 2493762, 2493890,
    2501034, 498157, 2568322, 3715392, 4525378, 1382890, 1675296, 5846402, 2527620, 2431138,
    1546661, 2525572, 5736876, 2664805, 3582114, 2533765, 2527684, 2500997]
/-- Ordered certificate data `quadCut1r1x10_cuts_t22` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t22 : List Nat :=
  [299138, 2395591, 3673447, 533634, 98402, 2722914, 2723139, 2730307, 626019, 3673448, 626026,
    593219, 595267, 641347, 5737570, 1676746, 3744898, 524514, 1671490, 4827498, 2624741, 1379690,
    298442, 5882184, 5475591, 2399560, 3483172, 2703588, 2703908, 3684644, 592420, 528416,
    2670720, 5816449, 639232, 2736448, 2670624, 524320, 1081472, 524544, 525568, 565408, 630944,
    631296, 265510, 262432, 2535745, 2590189, 369134, 98561, 100609, 4292871, 100615, 231687,
    2395399, 1350919, 2525601]
/-- Ordered certificate data `quadCut1r1x10_cuts_t23` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_t23 : List Nat :=
  [3679394, 330915, 330979, 2428133, 1346882, 331075, 1379653, 1379655, 3444162, 5770690, 3679682,
    2395594, 4531426, 337218, 331011, 2723075, 1681667, 1412584, 3777002, 333280, 1377768,
    1379816, 1380680, 333290, 633322, 4394442, 569706, 335176, 1380744, 627178, 3771490, 2428165,
    331107, 3476840, 1379656, 232776, 2719970, 2723079, 198020, 235908, 1612100, 569700, 5850243,
    3545217, 1380840, 2433512, 2433551, 199940, 168259, 529731, 2429353, 371177, 1453545, 2698601,
    601643, 1344930, 2164130, 198052, 5614061, 4427175, 429479, 5475591, 1149191, 3574177, 639503,
    3482914, 371113, 634349, 539105]

private theorem ok_t0 : validCell 18 20 moves L1 L2 10 0 quadCut1r1x10_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 10 1 quadCut1r1x10_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 10 2 quadCut1r1x10_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 10 3 quadCut1r1x10_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 10 4 quadCut1r1x10_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 10 5 quadCut1r1x10_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 10 6 quadCut1r1x10_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 10 7 quadCut1r1x10_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 10 8 quadCut1r1x10_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 10 9 quadCut1r1x10_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 10 10 quadCut1r1x10_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 10 11 quadCut1r1x10_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 10 12 quadCut1r1x10_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 10 13 quadCut1r1x10_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 10 14 quadCut1r1x10_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 10 15 quadCut1r1x10_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 10 16 quadCut1r1x10_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 10 17 quadCut1r1x10_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 10 18 quadCut1r1x10_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 10 19 quadCut1r1x10_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 10 20 quadCut1r1x10_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 10 21 quadCut1r1x10_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 10 22 quadCut1r1x10_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 10 23 quadCut1r1x10_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x10_cuts_r1_x10` for the quad cut1r1x10 case. -/
noncomputable def quadCut1r1x10_cuts_r1_x10 : List (List Nat) :=
  [quadCut1r1x10_cuts_t0, quadCut1r1x10_cuts_t1, quadCut1r1x10_cuts_t2, quadCut1r1x10_cuts_t3,
    quadCut1r1x10_cuts_t4, quadCut1r1x10_cuts_t5, quadCut1r1x10_cuts_t6, quadCut1r1x10_cuts_t7,
    quadCut1r1x10_cuts_t8, quadCut1r1x10_cuts_t9,
    quadCut1r1x10_cuts_t10, quadCut1r1x10_cuts_t11, quadCut1r1x10_cuts_t12,
      quadCut1r1x10_cuts_t13, quadCut1r1x10_cuts_t14, quadCut1r1x10_cuts_t15,
      quadCut1r1x10_cuts_t16, quadCut1r1x10_cuts_t17, quadCut1r1x10_cuts_t18,
    quadCut1r1x10_cuts_t19, quadCut1r1x10_cuts_t20, quadCut1r1x10_cuts_t21,
      quadCut1r1x10_cuts_t22, quadCut1r1x10_cuts_t23]

theorem cut_r1_x10 : validRepRound 18 20 moves L1 L2 10 quadCut1r1x10_cuts_r1_x10 = true := by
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
