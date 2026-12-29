/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x8 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x8_cuts_t0` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t0 : List Nat :=
  [696804, 2761248, 303594, 629289, 2836673, 761126, 2836677, 762150, 2526504, 3743907, 3738917,
    430376, 4787360, 2690210, 1281314, 2231816, 2694438, 267788, 234786, 2803909, 529504, 540106,
    529920, 1578499, 529930, 1477922, 1281570, 1478178, 2526761, 3575075, 593417]
/-- Ordered certificate data `quadCut2r1x8_cuts_t1` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t1 : List Nat :=
  [2532714, 697706, 701802, 2400576, 295271, 2771139, 596165, 1646786, 2793996, 704012, 3850756,
    3414407, 696711, 2753959, 3680772, 303628, 2433548, 662854, 662886, 662890, 597189, 2496834,
    2261474, 1212902]
/-- Ordered certificate data `quadCut2r1x8_cuts_t2` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t2 : List Nat :=
  [2365931, 5977378, 739842, 3507462, 361992, 3839458, 694786, 3741890, 706754, 3737030, 3742146,
    2693574, 605638, 703974, 1448386, 1552878, 3507494, 5680585, 693442, 2868576, 591042, 2724133]
/-- Ordered certificate data `quadCut2r1x8_cuts_t3` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t3 : List Nat :=
  [3716555, 759209, 766377, 776257, 1249537, 33058, 2655523, 724264, 2524256, 558176, 570464,
    3245344, 3704096, 5803296, 5377320, 1246304, 199936, 2524480, 695586, 164960, 3312928,
    3310912, 497155, 4625930, 431200, 2528771, 2297888, 2535950, 1248704, 1478080, 432579,
    2535939, 742761, 2872482, 2872610, 1807777, 529932, 3905025, 1807885, 529792, 563394, 4725250,
    529858, 2330950, 4426947, 230595, 2534857, 667081, 2766281, 437609, 1486283, 1513668, 2526531,
    3278282, 99619]
/-- Ordered certificate data `quadCut2r1x8_cuts_t4` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t4 : List Nat :=
  [297353, 395753, 1346060, 1346063, 2793928, 2793730, 2793922, 2793954, 2793960, 696814, 2794018,
    2794024, 2794030, 563490, 771362, 759938, 1552933, 2360611, 501197, 1709571, 665093, 132642,
    3847652, 5677605, 2629793, 2630181, 3683877, 2400577, 2788546, 3842502, 693442, 2363844,
    2793956, 2531812, 2429348, 765058, 2796740, 495875, 266792, 664069, 659939, 2758159, 493091,
    500007, 2363880, 397864]
/-- Ordered certificate data `quadCut2r1x8_cuts_t5` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t5 : List Nat :=
  [2500137, 2663977, 3515952, 2500144, 2758721, 673255, 4531425, 2598113, 4696289, 403649,
    4531655, 2468297, 2599369, 4697545, 1419559, 1546466, 2873636, 3922048, 726144, 229924,
    1179810, 3379460, 696648, 5985672, 4937098, 633281, 708040, 633288, 3449095, 299463, 2429383,
    1352232, 500265, 1544750, 1549870, 5940481, 4891911, 2795969, 4854147, 2768163]
/-- Ordered certificate data `quadCut2r1x8_cuts_t6` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t6 : List Nat :=
  [635370, 1684010, 2527490, 2527522, 430376, 2527682, 2527688, 3576265, 2527746, 2527752,
    2527758, 1684009, 632297, 1709600, 398887, 2635232, 403816, 1385991, 760002, 197090, 754146,
    3412262, 4628999, 2524385, 3409415, 2524679, 2535809, 705026, 2527526, 2531622, 2798854,
    2691202, 3576068, 659586, 2800998, 465090, 3608772, 698816, 701966, 535040, 3847625, 436709,
    431655, 2758185, 693536, 697870]
/-- Ordered certificate data `quadCut2r1x8_cuts_t7` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t7 : List Nat :=
  [2500111, 2490895, 3548720, 2568752, 1812642, 4698273, 1554917, 4698373, 5712360, 3647976,
    3652072, 5744801, 2500769, 500865, 2856001, 164133, 2333158, 3381443, 662723, 738822, 1754338,
    3888582, 493825, 4428170, 494024, 133576, 5476810, 430540, 2593025, 4592065, 700677, 2800901,
    3584453, 1487374, 436751, 4592069, 1452552, 1747464, 5936448, 2430432]
/-- Ordered certificate data `quadCut2r1x8_cuts_t8` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t8 : List Nat :=
  [369094, 2466249, 2527553, 263459, 1312259, 1312265, 1647107, 2771042, 2771458, 1712643, 598499,
    2761187, 1722851, 3810402, 427523, 669187, 1722895, 657890, 264719, 1712655, 4463910, 4529446,
    335302, 336326, 335305, 2429217, 708000, 692749, 668162]
/-- Ordered certificate data `quadCut2r1x8_cuts_t9` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t9 : List Nat :=
  [2862640, 636296, 2366626, 5936616, 2752808, 459112, 702824, 666912, 461160]
/-- Ordered certificate data `quadCut2r1x8_cuts_t10` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t10 : List Nat :=
  [3312704, 1478176, 1480224, 2264610, 538080, 1586720, 1586735, 2793857, 472324, 3618280,
    2801121, 1215776, 429344, 2528544, 2495552, 267808, 533024, 1216041, 628002, 1480233, 636457,
    4928996, 5979620, 505092, 736516, 736744, 133475, 692779, 300578]
/-- Ordered certificate data `quadCut2r1x8_cuts_t11` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t11 : List Nat :=
  [2562608, 2831586, 264650, 464355, 2659822, 568781, 4854217, 365005, 634317]
/-- Ordered certificate data `quadCut2r1x8_cuts_t12` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t12 : List Nat :=
  [3913129, 4464098, 232994, 3805474, 758306, 134274, 3902594, 3673348, 3902722, 2854148, 331012,
    332068, 1811714, 1385768, 3684804, 539182, 659586, 4661736, 3684836, 527490, 2294179, 2787815]
/-- Ordered certificate data `quadCut2r1x8_cuts_t13` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t13 : List Nat :=
  [2359720, 2298338, 2298082, 573922, 233965, 235585, 3678304, 1818720, 3920993, 762112, 1646851,
    1820931, 3820003, 2400800, 663648, 671840, 1824193, 772547, 5949934, 2761248, 666144, 2400808,
    3817859, 2630019, 5906988, 725474, 597486, 4784611, 262240, 524384, 2621920, 3670499, 3752419,
    301547, 661995, 753794, 5998114, 656642, 2839940, 4933760, 737408, 1710433, 656938, 3807777,
    1710635, 656707, 3613160, 1813700, 464360, 2364904, 1515944, 467437, 2802056, 2695552, 606688]
/-- Ordered certificate data `quadCut2r1x8_cuts_t14` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t14 : List Nat :=
  [756239, 430374, 438665, 2528771, 3378404, 2821604, 3280100, 741858, 1788386, 5836003, 669226,
    3739111, 2695662, 3575008, 2690274, 2804270, 696814, 2329729, 432612, 727524, 329096, 656480,
    3744224, 1788418, 2695695, 593455, 1705504, 656931, 656940, 1647074, 1647106]
/-- Ordered certificate data `quadCut2r1x8_cuts_t15` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t15 : List Nat :=
  [2535811, 397740, 569765, 266668, 2498988, 1477762, 2264192, 756964, 726404, 726436, 726444,
    724196, 2860418, 332330, 2527786, 3278374, 3913029, 430405, 2626917, 3638822, 438826, 2602538,
    1721636, 2770210]
/-- Ordered certificate data `quadCut2r1x8_cuts_t16` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t16 : List Nat :=
  [300418, 263625, 3769409, 2328002, 3899684, 2836641, 3743014, 4966596, 2429289, 2433481, 168486,
    758310, 759334, 3910948, 2426306, 369097, 371145, 2432457, 525858, 761385, 230958, 5603620,
    2851369, 2564521, 132161, 656449, 3919042, 2637349, 4964902, 537126, 536773, 1377474, 3516868,
    2859492, 165318, 2459078, 2463174, 1810722, 2364866, 369092, 767529, 3907714, 3852708,
    3380672, 2796996, 601284, 590116, 772388, 3749158, 761120, 433705, 3918118, 605378, 769218,
    1081540, 503075, 1410435, 5778819, 601475, 3649059, 1418338, 533602, 635432, 633392]
/-- Ordered certificate data `quadCut2r1x8_cuts_t17` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t17 : List Nat :=
  [738597, 1617189, 2665764, 568484, 4458858, 297322, 300554, 1352039, 3875872, 656449, 2762145,
    3811746, 694562, 531950, 361008, 3680674, 525376, 2631073, 2792960, 166339, 1549476, 1752517,
    2832740]
/-- Ordered certificate data `quadCut2r1x8_cuts_t18` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t18 : List Nat :=
  [2736549, 303495, 3449292, 2425193, 754025, 3179051, 3849700, 4688068, 2787524, 133316, 3838148,
    1748390, 4632070, 268815, 2872516, 673262, 133574, 2669035, 133572, 3684416, 3680320, 2630754,
    1345059, 3442217, 4892193, 328768, 525376, 1578082]
/-- Ordered certificate data `quadCut2r1x8_cuts_t19` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t19 : List Nat :=
  [2560521, 2803147, 566731, 4358671, 565600, 1585348, 538086, 538087, 33193]
/-- Ordered certificate data `quadCut2r1x8_cuts_t20` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t20 : List Nat :=
  [438597, 2535752, 2164071, 3477798, 3772612, 5875908, 2789572, 707780, 563693, 2670061, 3719693,
    1511780, 767529, 5710372, 707846, 164136, 707844, 3506601, 3346628, 3540032, 2458722, 2589794,
    1585664, 1705024, 525410, 539746, 4592129, 3682831]
/-- Ordered certificate data `quadCut2r1x8_cuts_t21` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t21 : List Nat :=
  [4867625, 2797103, 426403, 393640, 3277224, 263460, 263461, 1344708, 573931]
/-- Ordered certificate data `quadCut2r1x8_cuts_t22` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t22 : List Nat :=
  [667970, 4394180, 3870180, 2329825, 3672129, 2834690, 538088, 3709414, 2426375, 4392452, 296452,
    296164, 2602472, 2801133, 662020, 694788, 709124, 2637058, 3611110, 472552, 506344, 2833896,
    525826, 737800, 727567, 4766182, 2660879, 2534891, 529473, 704577, 3344514, 3280230, 2529574,
    1588354, 3651846, 3578050, 2766082, 2767108, 472326, 268815, 1481186, 2636036, 672004, 330882,
    333954, 462020, 3411428, 200166, 560614, 2560262, 727523, 729615, 3887363, 3345892, 297486,
    394304, 1519680, 1622212, 462144, 1587520, 469472, 3615232, 4654400, 494128]
/-- Ordered certificate data `quadCut2r1x8_cuts_t23` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_t23 : List Nat :=
  [635308, 5879212, 668204, 1487269, 458982, 2556390, 1507815, 229863, 722216, 758242, 2497633,
    2495841, 3642722, 529473, 571952, 3638626, 525410, 2491745, 2822691, 675072, 1380615, 2465190,
    1452262]

private theorem ok_t0 : validCell 18 24 moves L1 L2 8 0 quadCut2r1x8_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 8 1 quadCut2r1x8_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 8 2 quadCut2r1x8_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 8 3 quadCut2r1x8_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 8 4 quadCut2r1x8_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 8 5 quadCut2r1x8_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 8 6 quadCut2r1x8_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 8 7 quadCut2r1x8_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 8 8 quadCut2r1x8_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 8 9 quadCut2r1x8_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 8 10 quadCut2r1x8_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 8 11 quadCut2r1x8_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 8 12 quadCut2r1x8_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 8 13 quadCut2r1x8_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 8 14 quadCut2r1x8_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 8 15 quadCut2r1x8_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 8 16 quadCut2r1x8_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 8 17 quadCut2r1x8_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 8 18 quadCut2r1x8_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 8 19 quadCut2r1x8_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 8 20 quadCut2r1x8_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 8 21 quadCut2r1x8_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 8 22 quadCut2r1x8_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 8 23 quadCut2r1x8_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x8_cuts_r1_x8` for the quad cut2r1x8 case. -/
noncomputable def quadCut2r1x8_cuts_r1_x8 : List (List Nat) :=
  [quadCut2r1x8_cuts_t0, quadCut2r1x8_cuts_t1, quadCut2r1x8_cuts_t2, quadCut2r1x8_cuts_t3,
    quadCut2r1x8_cuts_t4, quadCut2r1x8_cuts_t5, quadCut2r1x8_cuts_t6, quadCut2r1x8_cuts_t7,
    quadCut2r1x8_cuts_t8, quadCut2r1x8_cuts_t9,
    quadCut2r1x8_cuts_t10, quadCut2r1x8_cuts_t11, quadCut2r1x8_cuts_t12, quadCut2r1x8_cuts_t13,
      quadCut2r1x8_cuts_t14, quadCut2r1x8_cuts_t15, quadCut2r1x8_cuts_t16, quadCut2r1x8_cuts_t17,
      quadCut2r1x8_cuts_t18,
    quadCut2r1x8_cuts_t19, quadCut2r1x8_cuts_t20, quadCut2r1x8_cuts_t21, quadCut2r1x8_cuts_t22,
      quadCut2r1x8_cuts_t23]

theorem cut_r1_x8 : validRepRound 18 24 moves L1 L2 8 quadCut2r1x8_cuts_r1_x8 = true := by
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
