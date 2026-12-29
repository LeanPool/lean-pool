/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x7 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x7_cuts_t0` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t0 : List Nat :=
  [2564579, 2793955, 4557186, 1804674, 363906, 500195, 134240, 2756864, 2329923, 2563555, 1547754,
    466410, 2760006, 2769222, 768451, 5877064, 2464138, 2862562, 1418722, 5705027, 506179,
    1519050, 506346, 2563395, 657897, 671209, 691559, 701963]
/-- Ordered certificate data `quadCut2r1x7_cuts_t1` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t1 : List Nat :=
  [559433, 2803017, 1818887, 663040, 659814, 269504, 663051, 3380736, 630112, 1282406, 2498059,
    668171, 1819073, 2823726]
/-- Ordered certificate data `quadCut2r1x7_cuts_t2` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t2 : List Nat :=
  [1649057, 1648865, 1755553, 1649063, 337121, 573670, 2656745, 1621219, 597447, 5881319, 3753415,
    1678824, 2567651, 503267, 2670055, 637409, 561706, 572970]
/-- Ordered certificate data `quadCut2r1x7_cuts_t3` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t3 : List Nat :=
  [763142, 3908902, 401921, 634181, 167460, 658980, 661028, 657732, 2692392, 3378472, 234792,
    3378696, 4429320, 2264585, 3706377, 99687]
/-- Ordered certificate data `quadCut2r1x7_cuts_t4` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t4 : List Nat :=
  [4595843, 4596100, 267651, 369101, 300325, 4494761, 300549, 4494857, 4494861, 365993, 626016,
    232938, 1678822, 2731498, 637419, 2832736, 3870016, 234659]
/-- Ordered certificate data `quadCut2r1x7_cuts_t5` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t5 : List Nat :=
  [2565666, 662853, 663077, 398660, 2765024, 557286, 1716450, 1441984, 2752704, 2764992, 572646,
    403648, 403686, 2627814, 2595046, 2722208, 539878, 4789775, 1690127, 393440, 3813606]
/-- Ordered certificate data `quadCut2r1x7_cuts_t6` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t6 : List Nat :=
  [1450344, 401860, 401864, 3780738, 5677316, 4956520, 630914, 630050, 1674532, 636196, 3575140,
    1643971, 269602, 2794787, 3478752, 660704, 4855271, 660992, 3313153, 658945, 660993, 661007,
    526759, 2772480, 2756108, 2634156, 2397413, 2397696, 2397701, 3444225, 675343, 2732416,
    2561541, 729540, 298345, 5677380, 5677384, 726439, 563552, 431592]
/-- Ordered certificate data `quadCut2r1x7_cuts_t7` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t7 : List Nat :=
  [499080, 700803, 2532907, 2690403, 498216, 704040, 533793, 2830529, 2534894, 664079, 435555,
    435459, 435560, 1346915, 5669419, 2532904, 428360, 429376, 3410244]
/-- Ordered certificate data `quadCut2r1x7_cuts_t8` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t8 : List Nat :=
  [3842212, 266757, 134305, 692613, 365057, 5612034, 401922, 766466, 1412481, 658624, 527686,
    371175, 1382889, 367011]
/-- Ordered certificate data `quadCut2r1x7_cuts_t9` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t9 : List Nat :=
  [698785, 1616102, 2658791, 2664935, 231815, 567777, 3540194, 4654242, 721191, 4922759, 3378663,
    1519973, 3674336, 4493376, 366113, 463170, 471362, 3278050, 1383777, 3380449, 168263, 1449319,
    3547330, 4525537, 695521, 4821056, 626912, 3769570, 626914, 3772704, 3772706, 626983, 2491621]
/-- Ordered certificate data `quadCut2r1x7_cuts_t10` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t10 : List Nat := [739588,2863618,2434529,3414433]
/-- Ordered certificate data `quadCut2r1x7_cuts_t11` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t11 : List Nat :=
  [1618017, 33059, 2130307, 2130313, 2667009, 1248745]
/-- Ordered certificate data `quadCut2r1x7_cuts_t12` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t12 : List Nat :=
  [1450499, 2755109, 635043, 3811753, 661929, 399652, 567744, 661029, 1381601]
/-- Ordered certificate data `quadCut2r1x7_cuts_t13` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t13 : List Nat :=
  [4292802, 1278146, 3244546, 232973, 229538, 302528, 3743207, 689613, 2858511, 2760064, 3677574,
    3906950, 755080, 3448224, 335270, 664032, 758248, 665088, 4425094, 2622854, 2727328, 3777952,
    330144, 335264, 2853353, 2853358, 4425096, 368040, 630184, 634280, 630022, 3778048, 1708555,
    2329058, 5545088, 533732, 3448228, 2629028, 1711460, 4463680, 2465122, 662883, 66946, 3379723,
    531882, 630017, 628232, 637451, 2727107, 1279369, 2497830, 3380712, 67042, 623811]
/-- Ordered certificate data `quadCut2r1x7_cuts_t14` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t14 : List Nat :=
  [665026, 303565, 3777986, 675266, 3581378, 401869, 3548621, 3813699, 2863658, 2857344, 755180,
    100581, 755077, 1575399, 99717, 6018540, 690670, 1314085, 3582247, 2828583, 3917184, 4883948,
    2854272, 536866, 562656, 395329, 4589697, 3541249, 1444100, 1673505, 297121, 3887433]
/-- Ordered certificate data `quadCut2r1x7_cuts_t15` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t15 : List Nat :=
  [1708130, 2494851, 1479072, 3408386, 2366978, 4428301, 1315341, 269837, 397408, 688648, 1282572,
    131266, 2760036, 703816, 736772, 503112, 563494, 2661670, 202022, 2333193, 2660873, 739846]
/-- Ordered certificate data `quadCut2r1x7_cuts_t16` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t16 : List Nat :=
  [1711459, 657803, 2727008, 627180, 698882, 5935394, 698658, 332297, 698889, 433478, 2431535,
    698855, 334087, 3480039, 4528679, 334376, 2602310, 1476966]
/-- Ordered certificate data `quadCut2r1x7_cuts_t17` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t17 : List Nat :=
  [435584, 771203, 2867687, 775464, 1821096, 2871720, 1823148, 1723820, 400877, 531949, 2729377,
    1716641, 1723809, 4328704, 2429344, 3707303, 1517792, 4657536, 2432418, 2331117, 3280096,
    229762, 495840, 2593024, 495879, 1785094, 736646, 736648, 2328044, 2858477, 6001064, 533985,
    537057, 1588550, 539977, 496837, 2298400, 168480, 202272, 501153, 639402, 1414406, 726278,
    364800, 3313920, 1414400, 2299136, 369952, 503078, 1621216, 3511783, 601376]
/-- Ordered certificate data `quadCut2r1x7_cuts_t18` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t18 : List Nat :=
  [269771, 598444, 694565, 4392321, 3840389, 694665, 4594048, 2623650, 165249, 770338, 2787813,
    2853026, 773152, 2870433, 6002849, 198818, 362977, 2197568, 3578241, 2263520, 759264, 739623,
    2365733, 641509, 675072, 632864, 1720581, 2771205, 730503, 2298380, 2824577, 131457, 4391297,
    301441, 725217, 197132, 131596, 370848, 606369, 537764, 606465, 590085, 1452417, 1520966,
    3572138, 437537, 437577, 2818338, 2534432, 437536]
/-- Ordered certificate data `quadCut2r1x7_cuts_t19` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t19 : List Nat :=
  [3650944, 2602310, 525506, 1605826, 1622210, 2688290, 4227366, 3670310, 525606, 2392193,
    2523265, 2532481, 3637444, 426433, 426436, 5734852, 2602436, 1654218, 5669060, 1474757,
    5675302, 2523329, 2602180, 596258, 572738, 3718470, 1622342, 3641799, 2529572, 496074, 431556,
    497092, 557378, 524614, 1216839, 2594120, 2594248, 2692552, 2702792, 431562, 505290, 2395623,
    2396647, 434502, 496900, 1183047, 2264391, 2624839, 528711, 2626887]
/-- Ordered certificate data `quadCut2r1x7_cuts_t20` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t20 : List Nat :=
  [4857291, 3813931, 675363, 675371, 2722283, 2467270, 2735587, 667080, 3647971, 2430435, 497123,
    768518, 564675, 2770339, 4854179, 2768227, 5736939, 3784171, 560547, 673192, 1409376, 655712,
    2731360, 666976, 675168, 2768131, 4865384]
/-- Ordered certificate data `quadCut2r1x7_cuts_t21` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t21 : List Nat :=
  [2758052, 2262442, 2753962, 2758058, 229637, 461322, 131333, 1744133, 655781, 2228648, 400933,
    3841573, 668197, 709157, 2806314, 1478189, 2756141, 3246406, 429478, 668069, 4293032, 560685,
    673325, 100813, 65798, 3246502, 100806, 724426, 196802, 196898, 196962, 3342694, 3342697]
/-- Ordered certificate data `quadCut2r1x7_cuts_t22` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t22 : List Nat :=
  [660014, 725550, 741934, 1672516, 675140, 663876, 675364, 708964, 658851, 658979, 4862308,
    4695235, 468451, 1549795, 632291, 637411, 5881315, 1549798, 566755, 3717603, 5815779, 640259,
    2735592, 657763, 1554627, 1554918, 2756004, 2756132, 673092, 3814756, 637487, 4864131, 298467,
    2668073, 2657834, 491715, 2636072, 264749, 262693, 524611, 730436]
/-- Ordered certificate data `quadCut2r1x7_cuts_t23` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_t23 : List Nat :=
  [134701, 655776, 560554, 658986, 658756, 673188, 658858, 1707556, 2265516, 2622955, 4725163,
    233895, 235943, 2332900, 531815, 2661729, 229540, 229733]

private theorem ok_t0 : validCell 18 24 moves L1 L2 7 0 quadCut2r1x7_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 7 1 quadCut2r1x7_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 7 2 quadCut2r1x7_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 7 3 quadCut2r1x7_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 7 4 quadCut2r1x7_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 7 5 quadCut2r1x7_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 7 6 quadCut2r1x7_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 7 7 quadCut2r1x7_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 7 8 quadCut2r1x7_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 7 9 quadCut2r1x7_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 7 10 quadCut2r1x7_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 7 11 quadCut2r1x7_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 7 12 quadCut2r1x7_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 7 13 quadCut2r1x7_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 7 14 quadCut2r1x7_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 7 15 quadCut2r1x7_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 7 16 quadCut2r1x7_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 7 17 quadCut2r1x7_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 7 18 quadCut2r1x7_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 7 19 quadCut2r1x7_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 7 20 quadCut2r1x7_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 7 21 quadCut2r1x7_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 7 22 quadCut2r1x7_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 7 23 quadCut2r1x7_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x7_cuts_r1_x7` for the quad cut2r1x7 case. -/
noncomputable def quadCut2r1x7_cuts_r1_x7 : List (List Nat) :=
  [quadCut2r1x7_cuts_t0, quadCut2r1x7_cuts_t1, quadCut2r1x7_cuts_t2, quadCut2r1x7_cuts_t3,
    quadCut2r1x7_cuts_t4, quadCut2r1x7_cuts_t5, quadCut2r1x7_cuts_t6, quadCut2r1x7_cuts_t7,
    quadCut2r1x7_cuts_t8, quadCut2r1x7_cuts_t9,
    quadCut2r1x7_cuts_t10, quadCut2r1x7_cuts_t11, quadCut2r1x7_cuts_t12, quadCut2r1x7_cuts_t13,
      quadCut2r1x7_cuts_t14, quadCut2r1x7_cuts_t15, quadCut2r1x7_cuts_t16, quadCut2r1x7_cuts_t17,
      quadCut2r1x7_cuts_t18,
    quadCut2r1x7_cuts_t19, quadCut2r1x7_cuts_t20, quadCut2r1x7_cuts_t21, quadCut2r1x7_cuts_t22,
      quadCut2r1x7_cuts_t23]

theorem cut_r1_x7 : validRepRound 18 24 moves L1 L2 7 quadCut2r1x7_cuts_r1_x7 = true := by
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
