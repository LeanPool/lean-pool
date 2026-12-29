/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x3_cuts_t0` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t0 : List Nat :=
  [877952, 774339, 4077024, 943616, 6142380, 6134284, 1284620, 892428, 2565185, 3507296, 1986981,
    2766317, 3945957, 1901923, 942243, 3015811, 1573126, 1704198, 657669, 230821, 1757608,
    4084136, 3814824, 701864, 3028392, 5912040, 709101, 842209, 1983975, 3910785, 1825089, 767300,
    1606784, 231649, 361699]
/-- Ordered certificate data `quadCut3r1x3_cuts_t1` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t1 : List Nat :=
  [2967975, 5063906, 838023, 2704807, 5064103, 2660679, 164355, 786947, 1837571, 4981255, 506277,
    4046152, 723270, 657601, 5900482, 506018, 202146, 2594210, 3611042, 4692386, 3652002, 657894,
    2594881, 1512546, 300227, 201793, 2593857, 657935, 657926, 2561088, 458850, 464288, 164258,
    459170, 491938, 3652003, 2594218, 2770477, 869933, 873005]
/-- Ordered certificate data `quadCut3r1x3_cuts_t2` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t2 : List Nat := [337421,757223,934019,934276,955684]
/-- Ordered certificate data `quadCut3r1x3_cuts_t3` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t3 : List Nat :=
  [921057, 1722913, 1586470, 698924, 534058, 534059, 5908011, 672299, 532512, 958496, 966688,
    263424, 234821, 857417, 910821, 331139, 2927047, 234757, 234824]
/-- Ordered certificate data `quadCut3r1x3_cuts_t4` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t4 : List Nat := [2788905,869540,568676,822797]
/-- Ordered certificate data `quadCut3r1x3_cuts_t5` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t5 : List Nat :=
  [269827, 333326, 3872235, 395560, 303589, 269829, 269839, 4728325, 1714691, 696837]
/-- Ordered certificate data `quadCut3r1x3_cuts_t6` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t6 : List Nat :=
  [894340, 1709604, 562690, 863363, 961732, 977092, 6115684, 2969958, 2493926, 855531, 2787459,
    691555, 2970755, 4869283, 675107, 675109, 1723779, 2728329, 675209, 958859, 3047816, 3814914]
/-- Ordered certificate data `quadCut3r1x3_cuts_t7` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t7 : List Nat :=
  [1977506, 268806, 2624043, 1884716, 791083, 841096, 819592, 367812, 3682501]
/-- Ordered certificate data `quadCut3r1x3_cuts_t8` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t8 : List Nat :=
  [5850659, 4358566, 3539366, 2427011, 328995, 2758051, 600193, 657795, 1247363, 854147, 858243,
    563652, 607684, 1755588, 760301, 667109, 2839013, 674216]
/-- Ordered certificate data `quadCut3r1x3_cuts_t9` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t9 : List Nat :=
  [1551586, 2932231, 902432, 561440, 944354, 1810860, 3413381, 3908140, 754222, 864804, 567584,
    505351, 872999, 2433442, 660868, 862434, 927970, 1381604, 1643748, 398500, 3477792, 500072,
    5538177, 2392451, 164227]
/-- Ordered certificate data `quadCut3r1x3_cuts_t10` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t10 : List Nat :=
  [4493542, 2428132, 2460900, 3516644, 665825, 4860132, 3812580, 398465, 759073, 765220, 365665,
    4002913, 863361, 2960449, 3616033, 3609697, 4012129, 164961, 853089, 2397281, 2958433,
    4293795, 2902080, 591136, 591141, 623909, 594278, 2695529, 131430, 590182, 5167496, 969189,
    459297, 2757762, 2430244, 2364481, 726114]
/-- Ordered certificate data `quadCut3r1x3_cuts_t11` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t11 : List Nat :=
  [921057, 2919905, 943585, 660993, 840193, 2528385, 1979649, 2528769, 3577348, 833039, 4990409,
    2492941, 397824, 3876297, 2888995, 795939, 2758083, 660937, 4859337, 2299043, 1840579,
    1855939, 5001673, 4997411, 2021831, 3904835, 6034889, 529699, 3679753, 796169, 3949065,
    3020036]
/-- Ordered certificate data `quadCut3r1x3_cuts_t12` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t12 : List Nat := [497890,1644998,2787684]
/-- Ordered certificate data `quadCut3r1x3_cuts_t13` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t13 : List Nat :=
  [569897, 896256, 1181728, 1521158, 706982, 707014, 2804173]
/-- Ordered certificate data `quadCut3r1x3_cuts_t14` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t14 : List Nat :=
  [5736938, 2965007, 3063113, 2495970, 2863430, 2699754, 739392, 2819360, 722210, 3737890,
    1771810, 602402, 1782050, 930082, 1788194, 940322, 886882, 904290, 2591010, 887075, 737638,
    898306]
/-- Ordered certificate data `quadCut3r1x3_cuts_t15` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t15 : List Nat :=
  [5117024, 922755, 4497665, 3412256, 5033057, 2393347, 1679745, 3974241, 5139584, 303360,
    3023970, 4124770, 2265376, 1643816, 2466048, 2993408, 841825, 954787, 4919715, 1351841,
    3974305, 2727968, 3507456, 1680481, 1941920]
/-- Ordered certificate data `quadCut3r1x3_cuts_t16` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t16 : List Nat :=
  [461323, 1542667, 2827557, 4067424, 168355, 792109, 910728, 4526637, 465409, 735757, 725408,
    790944, 2822304, 1245670, 876641, 792771, 4790403, 5052547, 3742148, 956868, 969156, 167365,
    4999265, 2973891, 4019427, 4019428, 874788, 2804163, 1245542, 1441988, 2821284, 2230501,
    723205, 854539, 596454]
/-- Ordered certificate data `quadCut3r1x3_cuts_t17` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t17 : List Nat :=
  [3507712, 493056, 3853832, 370976, 100875, 1984674, 3033282, 4081861, 933318, 920838, 660672,
    1447174, 2699526, 4902280, 1742120, 771465, 370944, 4528384, 398528, 667840, 3852550, 4831616,
    667808, 399424, 759872, 4935048, 559460, 1738883, 690371, 854147, 859459, 1989028, 66019,
    3377635, 736608, 461157, 736613, 1908067, 2427403, 633321, 698857, 3853801, 698889, 4895209,
    5646624, 3781100, 2568576, 569737, 3781088, 1789416, 3846665, 3846671, 3780896, 2732425,
    2732521, 635272, 3846668, 4895113, 705929, 1520009, 571785, 640393, 4895212, 3853804, 2968833,
    1672680, 740609, 740833]
/-- Ordered certificate data `quadCut3r1x3_cuts_t18` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t18 : List Nat :=
  [757254, 1616097, 1619169, 561665, 466080, 1811973, 4068801, 4088264, 1518913, 466976, 791846,
    2558441, 468486, 506114, 801026, 834818, 2941186, 1882375, 3882376, 2930918, 570785, 4663328,
    468128, 3614880, 469153, 4663584, 2799904, 865762]
/-- Ordered certificate data `quadCut3r1x3_cuts_t19` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t19 : List Nat :=
  [2926817, 890368, 834912, 2932235, 2565475, 368802, 800929, 2898117, 2767333, 464353, 4851041,
    888224, 1578528, 1578539, 655713, 3980546, 3310946, 492930, 525698, 820610, 834946, 2933122,
    834952, 2932136, 2637228, 525858, 820770, 2933282, 2941474, 4721195, 525868, 689708, 820780,
    2933292, 6084140, 821805, 803373, 836141, 844333, 2922561, 6082625, 819458, 655714, 498082,
    3071363, 3071203, 972167, 1578533, 3017264, 526896, 1819181, 835116, 800961, 658530, 196962,
    3849608, 2556264, 2556328, 761251, 2785704, 506119, 1752392, 892259, 1514915, 2865571,
    1547779, 892419, 2989579, 905379, 1540456, 4898216, 2596365]
/-- Ordered certificate data `quadCut3r1x3_cuts_t20` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t20 : List Nat :=
  [657893, 2299397, 956942, 202181, 1477128, 426511, 655887, 660997]
/-- Ordered certificate data `quadCut3r1x3_cuts_t21` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t21 : List Nat :=
  [1903077, 592034, 602594, 395749, 400933, 2973232, 876076, 863622, 1552934, 867884, 867888,
    5546501, 669157, 926916, 436517, 469504, 469512, 3408432, 4008463, 704047, 1311239, 1352199,
    2432527, 502254, 697861, 867854, 867886, 1910320, 2798117]
/-- Ordered certificate data `quadCut3r1x3_cuts_t22` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t22 : List Nat :=
  [763397, 3912229, 6015536, 2862601, 963106, 33058, 1474850, 917794, 918818, 3749154, 931106,
    4109602, 936226, 5163298, 979234, 2003298, 3071266, 429351, 2425359, 3867170, 492079, 2523696]
/-- Ordered certificate data `quadCut3r1x3_cuts_t23` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_t23 : List Nat := [3785263,2722351,328228]

private theorem ok_t0 : validCell 18 30 moves L1 L2 3 0 quadCut3r1x3_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 3 1 quadCut3r1x3_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 3 2 quadCut3r1x3_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 3 3 quadCut3r1x3_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 3 4 quadCut3r1x3_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 3 5 quadCut3r1x3_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 3 6 quadCut3r1x3_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 3 7 quadCut3r1x3_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 3 8 quadCut3r1x3_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 3 9 quadCut3r1x3_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 3 10 quadCut3r1x3_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 3 11 quadCut3r1x3_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 3 12 quadCut3r1x3_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 3 13 quadCut3r1x3_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 3 14 quadCut3r1x3_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 3 15 quadCut3r1x3_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 3 16 quadCut3r1x3_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 3 17 quadCut3r1x3_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 3 18 quadCut3r1x3_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 3 19 quadCut3r1x3_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 3 20 quadCut3r1x3_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 3 21 quadCut3r1x3_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 3 22 quadCut3r1x3_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 3 23 quadCut3r1x3_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x3_cuts_r1_x3` for the quad cut3r1x3 case. -/
noncomputable def quadCut3r1x3_cuts_r1_x3 : List (List Nat) :=
  [quadCut3r1x3_cuts_t0, quadCut3r1x3_cuts_t1, quadCut3r1x3_cuts_t2, quadCut3r1x3_cuts_t3,
    quadCut3r1x3_cuts_t4, quadCut3r1x3_cuts_t5, quadCut3r1x3_cuts_t6, quadCut3r1x3_cuts_t7,
    quadCut3r1x3_cuts_t8, quadCut3r1x3_cuts_t9,
    quadCut3r1x3_cuts_t10, quadCut3r1x3_cuts_t11, quadCut3r1x3_cuts_t12, quadCut3r1x3_cuts_t13,
      quadCut3r1x3_cuts_t14, quadCut3r1x3_cuts_t15, quadCut3r1x3_cuts_t16, quadCut3r1x3_cuts_t17,
      quadCut3r1x3_cuts_t18,
    quadCut3r1x3_cuts_t19, quadCut3r1x3_cuts_t20, quadCut3r1x3_cuts_t21, quadCut3r1x3_cuts_t22,
      quadCut3r1x3_cuts_t23]

theorem cut_r1_x3 : validRepRound 18 30 moves L1 L2 3 quadCut3r1x3_cuts_r1_x3 = true := by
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
