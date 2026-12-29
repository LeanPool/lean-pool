/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3

/-! # Quad Cut3r1x5 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut3r1x5_cuts_t0` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t0 : List Nat :=
  [2261220, 262372, 458980, 4461796, 3612900, 774534, 666918, 2998758, 2960678, 1923366, 3611104,
    437802]
/-- Ordered certificate data `quadCut3r1x5_cuts_t1` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t1 : List Nat :=
  [2594881, 2595265, 504257, 2529475, 6151427, 891331, 871619, 1806593, 2870531, 904451, 871686,
    1544641, 911811, 1905096, 2986440, 5098756, 3772808, 496076, 759905, 758019, 201155, 626947,
    908548, 2862274, 199778, 900547, 2795044, 533602, 534626, 2933026, 943394, 694562, 694626,
    235875, 767328, 301417]
/-- Ordered certificate data `quadCut3r1x5_cuts_t2` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t2 : List Nat :=
  [532938, 876064, 834093, 5018017, 3969377, 2920875, 823652, 505355, 776544, 2962885, 2960841,
    2962889, 465322, 793037, 1960356]
/-- Ordered certificate data `quadCut3r1x5_cuts_t3` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t3 : List Nat :=
  [3915269, 2014664, 2804100, 805252, 808324, 808034, 808066, 942210, 942274, 809058, 337377,
    762945, 791840, 701966, 898537, 898575, 1513898, 469385, 365100, 674178, 3852418]
/-- Ordered certificate data `quadCut3r1x5_cuts_t4` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t4 : List Nat :=
  [165092, 2360548, 394468, 4461796, 3544292, 730501, 2930085, 2860421, 3543457, 1823109, 534024,
    874789]
/-- Ordered certificate data `quadCut3r1x5_cuts_t5` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t5 : List Nat :=
  [431464, 897551, 5085664, 4037056, 2988526, 891332, 876033, 3909003, 3916171, 2867558, 397800,
    692715, 1891812, 606766, 872897]
/-- Ordered certificate data `quadCut3r1x5_cuts_t6` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t6 : List Nat :=
  [2691168, 2691424, 604512, 2625698, 5072194, 823650, 771234, 1907008, 836930, 2966850, 771397,
    1644896, 843106, 1808746, 2922858, 5031236, 2660681, 596329, 856128, 858434, 201058, 563522,
    877892, 790915, 790979, 332226, 365004, 868801, 133218, 2958499, 837986, 2895364, 433250,
    437346, 2995587, 978307]
/-- Ordered certificate data `quadCut3r1x5_cuts_t7` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t7 : List Nat :=
  [4016678, 1984874, 803371, 696705, 836012, 836141, 1446376, 400777, 736547, 703780, 2899236,
    808228, 808034, 808067, 3947651, 301577, 368032, 863328, 708706, 971907, 971939]
/-- Ordered certificate data `quadCut3r1x5_cuts_t8` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t8 : List Nat :=
  [3480740, 4693121, 3644577, 3906722, 3644580, 3647652, 2490789, 2982048, 891168, 891360,
    5772546, 3380484, 1485123, 2332104, 1514946, 2858049, 1716645, 492705, 5473441, 3801574,
    807366, 5767662, 2755746, 672197, 3801582, 2624997, 741861, 396834, 905701, 907749, 2163873,
    2328737]
/-- Ordered certificate data `quadCut3r1x5_cuts_t9` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t9 : List Nat :=
  [426279, 2862434, 2796902, 393697, 831969, 1804642, 3986624, 819393, 606566, 1755494, 943522,
    838054, 404928, 132517, 269540, 296161]
/-- Ordered certificate data `quadCut3r1x5_cuts_t10` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t10 : List Nat :=
  [1283236, 1644801, 1181891, 734400, 734304, 736547]
/-- Ordered certificate data `quadCut3r1x5_cuts_t11` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t11 : List Nat :=
  [671142, 754017, 763435, 433347, 234755, 2533664, 2532809, 501193, 769577, 867881, 1924649,
    196705, 4063745, 924161, 5745067, 2432418, 5130797, 2935340, 933387, 502285, 600491, 3577059,
    2630977, 3684673, 431328, 538951, 1585479, 1479776, 435463, 472327, 435591, 435592, 2621930,
    2987200, 436704, 334310, 429536, 901610, 904480, 769568, 769152, 1781924]
/-- Ordered certificate data `quadCut3r1x5_cuts_t12` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t12 : List Nat :=
  [3480772, 3742916, 4794496, 3745984, 4008131, 3745988, 2917569, 823681, 823713, 2557414,
    1580290, 5677379, 3481924, 2433386, 1452387, 2959456, 5670315, 2820291, 734566, 742757,
    3868069, 3868075, 2525606, 741798, 840102, 842150, 461315, 2195648, 5570752, 590016, 2428096,
    1784294]
/-- Ordered certificate data `quadCut3r1x5_cuts_t13` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t13 : List Nat :=
  [1384644, 1248418, 671905, 671809, 674178, 1544512]
/-- Ordered certificate data `quadCut3r1x5_cuts_t14` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t14 : List Nat :=
  [525703, 978403, 468321, 197094, 333028, 360672, 885920, 4055201, 460192, 899488, 2893253,
    1904067, 505285, 1850821, 2958787, 900581]
/-- Ordered certificate data `quadCut3r1x5_cuts_t15` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t15 : List Nat :=
  [739813, 853440, 863758, 534690, 336194, 2628993, 2633099, 601483, 772620, 870924, 1924620,
    1581121, 2534656, 535847, 535879, 536903, 535881, 2524584, 2924705, 526753, 531873, 233893,
    832936, 532705, 3678434, 836993, 870529, 870913, 1718468, 132160, 4097568, 954912, 5840366,
    969262, 597551, 499182, 2432483, 5160463, 2997769, 3584256, 438535, 1520903]
/-- Ordered certificate data `quadCut3r1x5_cuts_t16` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t16 : List Nat := [3618219,968963,877061]
/-- Ordered certificate data `quadCut3r1x5_cuts_t17` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t17 : List Nat :=
  [732452, 2917858, 830946, 2660834, 2005484, 2922978, 830950, 902466, 3976386, 2829572, 1279173,
    229797, 1580489]
/-- Ordered certificate data `quadCut3r1x5_cuts_t18` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t18 : List Nat :=
  [595072, 3969378, 826786, 1875501, 132455, 1512900, 3584288, 2885127, 1846799, 4992560, 1840679,
    3812710, 368999, 798215, 797924, 961766, 961894, 794983, 2007399, 798055, 3059047, 975207,
    4992516, 798244, 1757538, 806184, 165223, 2921831, 2495712, 396512, 831906, 2696486, 623014,
    1789350, 628995, 3774726, 6082083, 400935, 730403, 4835622, 3584544, 2733609, 398880, 396615,
    977284, 975396, 975076]
/-- Ordered certificate data `quadCut3r1x5_cuts_t19` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t19 : List Nat :=
  [501154, 828834, 834978, 828962, 2333222, 2399789, 3972653, 1877549, 426409, 2532905, 428587,
    2786863, 2917858, 4720099, 2622957, 3671599, 4064803, 689639, 2802223, 690567, 369860,
    1516740, 1518788, 797892, 790818, 3040673, 3039657, 3381805, 3971629, 927009, 2923937,
    1284557, 3447341, 1284654, 1713446, 956877, 662054, 1515053, 1517101, 429472]
/-- Ordered certificate data `quadCut3r1x5_cuts_t20` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t20 : List Nat := [775718,3682798,933186]
/-- Ordered certificate data `quadCut3r1x5_cuts_t21` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t21 : List Nat :=
  [499841, 4037059, 895459, 1944079, 197063, 3684737, 1450340, 2600325, 899555, 469511, 561474,
    3707205, 6145538, 558565, 1721829, 4767109, 3684865, 2671116, 467457, 2564321, 461063, 667010,
    1745415, 941348, 939524, 697895, 4892208, 697572, 697860, 4892196, 939236, 2785831, 1746477,
    705930, 262599, 2990535, 461025, 3876293, 300487, 926949, 927173, 693703, 1971655, 697799,
    3024327, 939463, 1857987]
/-- Ordered certificate data `quadCut3r1x5_cuts_t22` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t22 : List Nat :=
  [664964, 1376453, 329190, 1485195, 2982307, 894371, 2724259, 1970601, 2986403, 894373, 838915,
    4039843, 2762052]
/-- Ordered certificate data `quadCut3r1x5_cuts_t23` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_t23 : List Nat :=
  [601571, 896483, 903651, 896515, 2429445, 2468367, 4041231, 1945103, 525804, 2633228, 527886,
    3075552, 3069420, 961920, 2992608, 1380843, 1380875, 3478031, 3510799, 4035087, 694659,
    1781125, 725509, 1452559, 1453583, 526817, 922091, 369828, 1451172, 1453220, 2982307, 2884109,
    786855, 4620706, 4096514, 3572237, 3572205, 2897421, 789799, 697508]

private theorem ok_t0 : validCell 18 30 moves L1 L2 5 0 quadCut3r1x5_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 30 moves L1 L2 5 1 quadCut3r1x5_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 30 moves L1 L2 5 2 quadCut3r1x5_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 30 moves L1 L2 5 3 quadCut3r1x5_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 30 moves L1 L2 5 4 quadCut3r1x5_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 30 moves L1 L2 5 5 quadCut3r1x5_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 30 moves L1 L2 5 6 quadCut3r1x5_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 30 moves L1 L2 5 7 quadCut3r1x5_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 30 moves L1 L2 5 8 quadCut3r1x5_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 30 moves L1 L2 5 9 quadCut3r1x5_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 30 moves L1 L2 5 10 quadCut3r1x5_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 30 moves L1 L2 5 11 quadCut3r1x5_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 30 moves L1 L2 5 12 quadCut3r1x5_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 30 moves L1 L2 5 13 quadCut3r1x5_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 30 moves L1 L2 5 14 quadCut3r1x5_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 30 moves L1 L2 5 15 quadCut3r1x5_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 30 moves L1 L2 5 16 quadCut3r1x5_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 30 moves L1 L2 5 17 quadCut3r1x5_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 30 moves L1 L2 5 18 quadCut3r1x5_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 30 moves L1 L2 5 19 quadCut3r1x5_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 30 moves L1 L2 5 20 quadCut3r1x5_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 30 moves L1 L2 5 21 quadCut3r1x5_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 30 moves L1 L2 5 22 quadCut3r1x5_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 30 moves L1 L2 5 23 quadCut3r1x5_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut3r1x5_cuts_r1_x5` for the quad cut3r1x5 case. -/
noncomputable def quadCut3r1x5_cuts_r1_x5 : List (List Nat) :=
  [quadCut3r1x5_cuts_t0, quadCut3r1x5_cuts_t1, quadCut3r1x5_cuts_t2, quadCut3r1x5_cuts_t3,
    quadCut3r1x5_cuts_t4, quadCut3r1x5_cuts_t5, quadCut3r1x5_cuts_t6, quadCut3r1x5_cuts_t7,
    quadCut3r1x5_cuts_t8, quadCut3r1x5_cuts_t9,
    quadCut3r1x5_cuts_t10, quadCut3r1x5_cuts_t11, quadCut3r1x5_cuts_t12, quadCut3r1x5_cuts_t13,
      quadCut3r1x5_cuts_t14, quadCut3r1x5_cuts_t15, quadCut3r1x5_cuts_t16, quadCut3r1x5_cuts_t17,
      quadCut3r1x5_cuts_t18,
    quadCut3r1x5_cuts_t19, quadCut3r1x5_cuts_t20, quadCut3r1x5_cuts_t21, quadCut3r1x5_cuts_t22,
      quadCut3r1x5_cuts_t23]

theorem cut_r1_x5 : validRepRound 18 30 moves L1 L2 5 quadCut3r1x5_cuts_r1_x5 = true := by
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
