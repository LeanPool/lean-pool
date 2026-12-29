/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x9 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x9_cuts_t0` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t0 : List Nat :=
  [1541668, 1541674, 2601514, 2600196, 361796, 736611, 2688129, 1808873, 5781798, 2867490]
/-- Ordered certificate data `quadCut2r1x9_cuts_t1` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t1 : List Nat :=
  [1214848, 362884, 365956, 1081898, 5440042, 198186, 2497025, 2688129, 4693318, 4687334, 361953,
    494854, 531777, 538944, 506176, 539968, 506182, 539018, 506208, 694601]
/-- Ordered certificate data `quadCut2r1x9_cuts_t2` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t2 : List Nat :=
  [493104, 627939, 3843434, 3375495, 759211, 494052, 2862631]
/-- Ordered certificate data `quadCut2r1x9_cuts_t3` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t3 : List Nat :=
  [2493994, 2457797, 1416389, 1382915, 3709475, 2603562, 2661573, 504362, 2603328, 1508672,
    3713571, 3713574, 3477987, 2658787, 5810659, 4523494, 4762086, 4523203, 499238, 3714474,
    2599268, 759143, 567715, 567718, 3746148, 2702692, 3786247, 3917319, 2870791, 632929, 1476706,
    1674560, 3411264, 4761990, 1674688, 4662720, 637376, 467328, 4759939, 1583494, 2670982,
    4759747, 264288, 2529378, 1485088, 2799941, 2755648, 3703142, 3713475, 1376710, 3713478,
    1378402]
/-- Ordered certificate data `quadCut2r1x9_cuts_t4` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t4 : List Nat :=
  [1752612, 2594344, 431364, 5936676, 1553956, 2799140, 431656, 461159, 4866571, 3773668, 3773988,
    1685028, 1756711, 1684868, 2635307, 2625926, 2626022, 771554, 564289, 705067, 639334, 2625931,
    2626027, 2789766, 3921324, 4719969, 639371, 528769, 265605, 436451, 4328742, 770439, 330284,
    371247, 767170]
/-- Ordered certificate data `quadCut2r1x9_cuts_t5` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t5 : List Nat :=
  [4659616, 4823456, 2738592, 3768877, 1638819, 1643648, 2704512, 590285, 2432416, 4794784,
    1681824, 471565, 1547680, 5880225, 2628106, 3611872, 5872864, 2563495, 695520, 641152,
    2738724, 641444, 604224, 462251, 1418564, 1451332, 1453380, 2862276, 2833968, 3612096,
    3612109, 604621, 3785952, 1416576, 1514880, 1518976, 1514924, 2694572, 2701740, 466375,
    3775968, 3783136, 1678720, 564608, 640384, 2467364, 1779242, 3649072, 3876388, 601284, 466345,
    528768, 528864, 528812, 528877, 1515040, 3710496, 1515053, 1711661, 466208, 5839936, 1318304,
    1515936, 2429222]
/-- Ordered certificate data `quadCut2r1x9_cuts_t6` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t6 : List Nat :=
  [232899, 4625957, 6010020, 2262564, 4621860, 1816100, 1816101, 1215936, 495051, 4721162,
    2590176, 3671567, 528908, 528911, 3749412, 2265219, 3683884, 496110, 2700846, 1544290, 727428,
    736644, 497153, 498180, 2625923, 2626019, 5935202, 1656323, 760324, 266435]
/-- Ordered certificate data `quadCut2r1x9_cuts_t7` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t7 : List Nat :=
  [4718987, 2628067, 4395535, 336234, 2429323, 336267, 400737, 502084, 3746182, 4529542, 1645958,
    4464001, 505322, 670188, 758153, 5411305, 168329, 4732298, 497124, 540138, 759177, 538090,
    5980588, 740780, 634336, 623079, 2462176, 365036, 725484, 536044, 732652, 737772, 3279340,
    4721132, 723436, 672864, 607692, 364012, 593388, 601580, 4424107, 3408299, 524640, 4885893,
    3244427, 494987, 500107, 3673483, 527843, 2625004, 594412, 606700, 4722155, 2228614, 133507,
    133603, 3705315, 3901923, 5804515, 1820131, 558560, 3212776, 5816847, 561571, 600257, 531946,
    571488, 472491, 657667, 2767330, 1511951, 3772943, 5708303, 629263, 1246729, 1247753, 1511948]
/-- Ordered certificate data `quadCut2r1x9_cuts_t8` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t8 : List Nat :=
  [3582500, 2361704, 762275, 756168, 765388, 672097, 2801824, 704869, 772547, 5740068, 405004,
    3813900, 395556, 568801, 626016, 563681, 571873, 1653217]
/-- Ordered certificate data `quadCut2r1x9_cuts_t9` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t9 : List Nat :=
  [691264, 2561512, 1512939, 759330, 3544610, 561544, 470538, 567393]
/-- Ordered certificate data `quadCut2r1x9_cuts_t10` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t10 : List Nat :=
  [762212, 757956, 1771040, 4792878, 2524289, 3769601, 5846561, 2430500, 460321, 2524705, 595503,
    603695, 2731399, 3779809, 5877121, 404871, 1683847]
/-- Ordered certificate data `quadCut2r1x9_cuts_t11` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t11 : List Nat :=
  [2785632, 367013, 334373, 333355, 503211, 1824200, 773505, 168164, 168324, 757988, 2855300,
    758151, 5707240, 2658529, 528875, 2724231, 460194, 771498, 2873898]
/-- Ordered certificate data `quadCut2r1x9_cuts_t12` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t12 : List Nat :=
  [504363, 3735908, 754020, 772452, 1654118, 590372, 595136, 2687328, 2459908, 1542468, 767338,
    4828388, 769347, 2459907, 2853187, 2864451, 427370, 3440834, 2785475, 2804768, 1344002,
    4948485, 773647]
/-- Ordered certificate data `quadCut2r1x9_cuts_t13` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t13 : List Nat :=
  [3740005, 2869573, 3842407, 2771306, 1380709, 2795879, 4919425, 1418496, 404736, 698923,
    3477857, 703975, 134661, 725509, 672961, 363879, 5475755, 2721153, 594437, 727524]
/-- Ordered certificate data `quadCut2r1x9_cuts_t14` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t14 : List Nat :=
  [134597, 1183174, 2724294, 594214, 595398, 2796967, 1546764, 1114535, 235936, 2294183, 1545733,
    199175, 199079, 760231, 499104, 3637671, 572640, 625057, 607655, 599264, 3744998, 1772902,
    533862, 2827622, 3440870, 5800359, 557280, 763110, 2834793, 1784361, 2830886, 1550631,
    3375296, 730662, 3344736, 494081, 404009, 502311, 495109, 637476, 435717, 636329, 3539366,
    3801514]
/-- Ordered certificate data `quadCut2r1x9_cuts_t15` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t15 : List Nat :=
  [2690400, 3740009, 601449, 2834561, 2822369, 1642849, 266601, 2331047, 540041, 2856164, 2330983,
    2867329, 333028, 526628, 737636, 2429351, 2432423, 3922148, 770337, 3475748, 2263169, 3680548,
    2835751, 561441, 431399, 364833, 568609, 363873, 364897, 5804457, 2666915, 5812644, 2658599,
    1610151, 2429353, 3549604, 2265505, 2663719, 1613223, 2861476, 761255, 759204, 168161,
    2822273, 2331875, 3641633, 539937, 2637185, 166115, 723463, 2697697, 535014, 600257, 5843430,
    2428395, 2265512]
/-- Ordered certificate data `quadCut2r1x9_cuts_t16` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t16 : List Nat := [2467040,5474849,1744419,1791523,2590244]
/-- Ordered certificate data `quadCut2r1x9_cuts_t17` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t17 : List Nat :=
  [3714340, 568649, 3866784, 229925, 3841573, 2771206, 2806246, 1707496, 774632, 666086, 3842539,
    133640, 2855174, 2869510, 775659, 2397739, 2872806, 1347744, 1515946, 2597152]
/-- Ordered certificate data `quadCut2r1x9_cuts_t18` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t18 : List Nat :=
  [1788128, 773446, 3888355, 5985731, 728518, 1791431, 2599968, 1580224, 5812781, 526464, 592000,
    3279360, 573997, 533926, 730662, 3870241, 3548717, 302342, 728326, 3679657, 2872712, 2866536,
    2789892, 3843599, 471460, 766379, 463044, 2869608, 2392489, 468257, 666849, 360871, 1411104,
    3442089, 4653481, 468394]
/-- Ordered certificate data `quadCut2r1x9_cuts_t19` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t19 : List Nat :=
  [706819, 706656, 1578244, 1578247, 3313927, 336362, 528647, 2430372, 4729257, 607460, 2836708,
    2670884, 594148, 594180, 2691335, 2623780, 5802276, 2624004, 526857, 590976, 2692324, 528808,
    529924, 1819144, 3883297, 3883304, 4922631, 738599, 3710375, 2704679, 2427172, 2631972,
    2501028, 566695, 537092, 3712295, 398852, 3719593, 4917444, 2632100, 736452, 3904871, 3707303,
    2332007, 3785128, 2724328, 659944, 559651, 6014339, 567683, 3717644, 603650, 570882, 2434342,
    298278, 665895, 4733448, 469416, 472586, 2865674, 472589, 3916301, 767490]
/-- Ordered certificate data `quadCut2r1x9_cuts_t20` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t20 : List Nat :=
  [1711201, 1640992, 1477025, 3672481, 2703717, 4829636, 2691269, 2691461, 604352, 1215012,
    3787141, 5914819, 4857345, 524802, 573966, 2660899]
/-- Ordered certificate data `quadCut2r1x9_cuts_t21` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t21 : List Nat :=
  [2364640, 165280, 234912, 464288, 3478951, 2430180, 2364807, 3410315, 3872167, 1771948, 2823596,
    4819296, 2837863, 3770496, 2427236, 3212704, 1377696, 2432416, 2566560, 3776864, 2361696,
    2828711, 2427307, 3775904, 3783072, 2767264, 3684864, 2770369, 531904, 728484, 1784269,
    3410179, 604577, 2825632, 2832801, 2694701, 1771936, 2366880, 3613088, 333126, 3783040,
    3775936, 3578912, 3781664, 2531680, 4427174, 2425255, 460224, 3605965, 3867085, 2566368,
    2566567, 4660608, 3612160, 3612173, 2760205, 2568448, 1788324, 2795943, 233600, 462976,
    5708928, 762208, 5709220, 5814816, 3376160, 2366816, 433504, 2366891, 466080, 466341, 3612192,
    3612205]
/-- Ordered certificate data `quadCut2r1x9_cuts_t22` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t22 : List Nat :=
  [1512774, 5742094, 4657697, 3608897, 2636898, 728454, 469415, 534951, 467271, 2691401, 1587527,
    1755561, 2567457, 463399, 2788780, 725409, 332198, 1577386, 3916103, 3914057, 1654880, 498786,
    499138, 671072, 499043, 605539, 5545410, 499147, 1547779, 5938274, 706819, 2804067, 706920,
    4831492, 638400, 5938626, 2863232, 1816769, 768289, 768294, 1816902]
/-- Ordered certificate data `quadCut2r1x9_cuts_t23` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_t23 : List Nat :=
  [561706, 2692544, 267715, 693699, 737764, 2637288, 2637284, 2703847, 533994, 1583364, 571950,
    563714, 2759178, 2771489, 762242]

private theorem ok_t0 : validCell 18 24 moves L1 L2 9 0 quadCut2r1x9_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 9 1 quadCut2r1x9_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 9 2 quadCut2r1x9_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 9 3 quadCut2r1x9_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 9 4 quadCut2r1x9_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 9 5 quadCut2r1x9_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 9 6 quadCut2r1x9_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 9 7 quadCut2r1x9_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 9 8 quadCut2r1x9_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 9 9 quadCut2r1x9_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 9 10 quadCut2r1x9_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 9 11 quadCut2r1x9_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 9 12 quadCut2r1x9_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 9 13 quadCut2r1x9_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 9 14 quadCut2r1x9_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 9 15 quadCut2r1x9_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 9 16 quadCut2r1x9_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 9 17 quadCut2r1x9_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 9 18 quadCut2r1x9_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 9 19 quadCut2r1x9_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 9 20 quadCut2r1x9_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 9 21 quadCut2r1x9_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 9 22 quadCut2r1x9_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 9 23 quadCut2r1x9_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x9_cuts_r1_x9` for the quad cut2r1x9 case. -/
noncomputable def quadCut2r1x9_cuts_r1_x9 : List (List Nat) :=
  [quadCut2r1x9_cuts_t0, quadCut2r1x9_cuts_t1, quadCut2r1x9_cuts_t2, quadCut2r1x9_cuts_t3,
    quadCut2r1x9_cuts_t4, quadCut2r1x9_cuts_t5, quadCut2r1x9_cuts_t6, quadCut2r1x9_cuts_t7,
    quadCut2r1x9_cuts_t8, quadCut2r1x9_cuts_t9,
    quadCut2r1x9_cuts_t10, quadCut2r1x9_cuts_t11, quadCut2r1x9_cuts_t12, quadCut2r1x9_cuts_t13,
      quadCut2r1x9_cuts_t14, quadCut2r1x9_cuts_t15, quadCut2r1x9_cuts_t16, quadCut2r1x9_cuts_t17,
      quadCut2r1x9_cuts_t18,
    quadCut2r1x9_cuts_t19, quadCut2r1x9_cuts_t20, quadCut2r1x9_cuts_t21, quadCut2r1x9_cuts_t22,
      quadCut2r1x9_cuts_t23]

theorem cut_r1_x9 : validRepRound 18 24 moves L1 L2 9 quadCut2r1x9_cuts_r1_x9 = true := by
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
