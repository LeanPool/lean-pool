/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x11 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x11_cuts_t0` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t0 : List Nat :=
  [2331808, 432680, 2692256, 2694304, 760358, 464992, 465184, 504135]
/-- Ordered certificate data `quadCut2r1x11_cuts_t1` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t1 : List Nat :=
  [2596295, 3574212, 1613122, 1752612, 3838081, 740896, 742945, 742948, 735716, 2802209, 705060,
    766471, 2498063, 32897, 2130372, 3638728, 2195748, 33060, 99620, 1772840, 2595272, 2818505,
    1772836, 1621313, 2589124, 5839110, 362953, 3854795, 395790, 4590085, 758155, 758283, 758284,
    630254, 632263, 262628, 501185]
/-- Ordered certificate data `quadCut2r1x11_cuts_t2` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t2 : List Nat :=
  [688547, 700843, 5747243, 699945, 766379, 775595, 3844653, 363049, 360969, 2490924, 66092,
    1808708, 3672609, 2400742, 1314280, 694790, 133577, 3836194, 1448488, 2787785, 467492, 434734,
    397768, 2722252, 1573408, 1645104, 2230817]
/-- Ordered certificate data `quadCut2r1x11_cuts_t3` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t3 : List Nat :=
  [3573858, 6009954, 264642, 4622786, 434626, 762306, 3913154, 2525635, 3683776, 472546, 4622400,
    526400, 3683392, 3573856, 2635202, 591936, 603200, 3684450, 3672512, 526786, 3576928, 606272,
    4628576, 757825, 4956618, 762178, 641344, 3784800, 2771266, 3887426, 2791618, 706918, 2523460,
    2523396, 500138, 4457002, 559590, 706022, 3886528, 1683875, 2624935]
/-- Ordered certificate data `quadCut2r1x11_cuts_t4` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t4 : List Nat :=
  [665098, 2703553, 657925, 2628801, 2694337, 665665, 665985, 368903]
/-- Ordered certificate data `quadCut2r1x11_cuts_t5` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t5 : List Nat :=
  [688610, 360942, 4563470, 393740, 776587, 1715722, 3899779, 2851211, 502276, 501259, 2852201,
    732522, 3905024, 1742337, 1711664, 2873856, 1621418, 2602405, 66030, 362990, 3605007, 766476,
    2797065, 700972, 775689, 1706244, 655909]
/-- Ordered certificate data `quadCut2r1x11_cuts_t6` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t6 : List Nat :=
  [2695527, 1641731, 3908964, 766347, 2294219, 765483, 4959782, 723401, 723497, 723502, 2698797,
    591275, 703908, 1610116, 2803076, 1314048, 434528, 427367, 363047, 1311236, 2261504, 164356,
    3866752, 131584, 132609, 131588, 332196, 707712, 2805092, 3776874, 2761066, 640388, 707972,
    1610122, 2789771, 4857157, 2793828]
/-- Ordered certificate data `quadCut2r1x11_cuts_t7` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t7 : List Nat :=
  [4491362, 2860130, 2860386, 3443043, 493923, 501091, 6006115, 769379, 3446113, 723040, 5736808,
    493827, 337315, 3908673, 3445857, 758881, 6005857, 2397539, 302177, 760929, 2430050, 3904865,
    759139, 3679297, 5743681, 234593, 1410530, 2659815, 3278177, 2794820, 500200, 230657, 3310657,
    3346691, 2332931, 2752675, 229829, 98725, 757157, 2794756, 5946888]
/-- Ordered certificate data `quadCut2r1x11_cuts_t8` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t8 : List Nat := [572967,533034,569571,760203]
/-- Ordered certificate data `quadCut2r1x11_cuts_t9` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t9 : List Nat :=
  [728386, 722178, 722248, 395756, 656741, 164229, 657928, 3768705, 628097, 167392, 2362861]
/-- Ordered certificate data `quadCut2r1x11_cuts_t10` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t10 : List Nat :=
  [168098, 431394, 5575970, 2592994, 1545762, 1545281, 2594337, 1681859, 202185, 202178, 2533666,
    2691492, 436452, 327908, 426212, 2662951, 1619495, 657928, 2754816, 165121, 4362753, 667904,
    2424961, 3848587, 299362]
/-- Ordered certificate data `quadCut2r1x11_cuts_t11` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t11 : List Nat :=
  [2534464, 364608, 430592, 402785, 2855302, 3917254, 766412, 364704, 1179777, 2399585, 765088,
    527584, 692485, 725156]
/-- Ordered certificate data `quadCut2r1x11_cuts_t12` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t12 : List Nat := [657865,497160,265735,363746]
/-- Ordered certificate data `quadCut2r1x11_cuts_t13` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t13 : List Nat :=
  [737475, 533891, 4733315, 2826467, 1581571, 1581152, 2630144, 760362, 366913, 2857281, 639296,
    4932128, 2799744, 2425289, 734659, 1508706, 2825700, 468196, 697572, 702692, 1347079, 2592263,
    672139, 672099, 2565507]
/-- Ordered certificate data `quadCut2r1x11_cuts_t14` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t14 : List Nat :=
  [594179, 627011, 627016, 765353, 629190, 704806, 760362, 525600, 3835168, 573857, 3718637]
/-- Ordered certificate data `quadCut2r1x11_cuts_t15` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t15 : List Nat :=
  [437696, 2499681, 733281, 730657, 721222, 725188, 395457, 562401, 2820389, 3246437, 362857,
    733377, 1791104, 2700736]
/-- Ordered certificate data `quadCut2r1x11_cuts_t16` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t16 : List Nat :=
  [329156, 469348, 364833, 2130080, 3768480, 2720928]
/-- Ordered certificate data `quadCut2r1x11_cuts_t17` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t17 : List Nat :=
  [65698, 2834880, 2756003, 2858509, 3516708, 1419780, 1413577]
/-- Ordered certificate data `quadCut2r1x11_cuts_t18` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t18 : List Nat :=
  [361764, 361601, 535745, 361761, 754977, 765217, 361665, 361668, 362017, 198180, 362022, 362025,
    3922412, 460321, 459808, 773408, 768480, 623104, 3913164, 4968940, 2851340, 754156, 758287,
    627872, 628224, 2725381, 622752, 1684641, 431266, 4967904, 6011364, 2725378, 773604, 3773956,
    754191, 6016527, 2603301, 562562]
/-- Ordered certificate data `quadCut2r1x11_cuts_t19` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t19 : List Nat :=
  [1478720, 732256, 732258, 2432259, 738864, 562703, 1409252, 1409348, 65863, 5603655, 2425156,
    4565316, 622887, 562433, 3604708, 622818]
/-- Ordered certificate data `quadCut2r1x11_cuts_t20` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t20 : List Nat :=
  [469444, 2720961, 3835073, 2804929, 637284, 733568]
/-- Ordered certificate data `quadCut2r1x11_cuts_t21` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t21 : List Nat :=
  [632864, 66945, 330145, 689697, 633344, 3443049, 3279273, 5441961, 2787881, 723501, 690601,
    4524452, 2623011, 690733, 5309997, 66980, 625024, 1344704, 689345, 533699, 2623014, 525505,
    525857, 4261281, 3671588, 2433414, 527651, 635268, 635008, 398496, 395648, 635264, 635040,
    635044, 635392, 675332, 635397, 635404]
/-- Ordered certificate data `quadCut2r1x11_cuts_t22` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t22 : List Nat :=
  [775363, 2265441, 3617156, 1520164, 1782155, 2689583, 2660834]
/-- Ordered certificate data `quadCut2r1x11_cuts_t23` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_t23 : List Nat :=
  [1778785, 397410, 397377, 2701634, 527680, 3844324, 1749220, 689543, 689379, 527917, 134704,
    1749252, 4894983, 775431, 5714180, 2799876]

private theorem ok_t0 : validCell 18 24 moves L1 L2 11 0 quadCut2r1x11_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 11 1 quadCut2r1x11_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 11 2 quadCut2r1x11_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 11 3 quadCut2r1x11_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 11 4 quadCut2r1x11_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 11 5 quadCut2r1x11_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 11 6 quadCut2r1x11_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 11 7 quadCut2r1x11_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 11 8 quadCut2r1x11_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 11 9 quadCut2r1x11_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 11 10 quadCut2r1x11_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 11 11 quadCut2r1x11_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 11 12 quadCut2r1x11_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 11 13 quadCut2r1x11_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 11 14 quadCut2r1x11_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 11 15 quadCut2r1x11_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 11 16 quadCut2r1x11_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 11 17 quadCut2r1x11_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 11 18 quadCut2r1x11_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 11 19 quadCut2r1x11_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 11 20 quadCut2r1x11_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 11 21 quadCut2r1x11_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 11 22 quadCut2r1x11_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 11 23 quadCut2r1x11_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x11_cuts_r1_x11` for the quad cut2r1x11 case. -/
noncomputable def quadCut2r1x11_cuts_r1_x11 : List (List Nat) :=
  [quadCut2r1x11_cuts_t0, quadCut2r1x11_cuts_t1, quadCut2r1x11_cuts_t2, quadCut2r1x11_cuts_t3,
    quadCut2r1x11_cuts_t4, quadCut2r1x11_cuts_t5, quadCut2r1x11_cuts_t6, quadCut2r1x11_cuts_t7,
    quadCut2r1x11_cuts_t8, quadCut2r1x11_cuts_t9,
    quadCut2r1x11_cuts_t10, quadCut2r1x11_cuts_t11, quadCut2r1x11_cuts_t12,
      quadCut2r1x11_cuts_t13, quadCut2r1x11_cuts_t14, quadCut2r1x11_cuts_t15,
      quadCut2r1x11_cuts_t16, quadCut2r1x11_cuts_t17, quadCut2r1x11_cuts_t18,
    quadCut2r1x11_cuts_t19, quadCut2r1x11_cuts_t20, quadCut2r1x11_cuts_t21,
      quadCut2r1x11_cuts_t22, quadCut2r1x11_cuts_t23]

theorem cut_r1_x11 : validRepRound 18 24 moves L1 L2 11 quadCut2r1x11_cuts_r1_x11 = true := by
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
