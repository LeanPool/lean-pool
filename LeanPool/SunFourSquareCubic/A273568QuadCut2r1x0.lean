/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x0 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x0_cuts_t0` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t0 : List Nat := [202281,2762880,2499009,2498753]
/-- Ordered certificate data `quadCut2r1x0_cuts_t1` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t1 : List Nat :=
  [1770691, 5309923, 3441859, 3409443, 3442211, 3449379, 2393638, 3606063, 708128, 1682976,
    3507751, 370912, 5876960, 707808, 1682983, 2805287, 536103, 5539299, 3442223, 2393574,
    4463107, 695840, 197730, 661602, 1705507, 368167, 493090, 2468199, 2426407, 2468391, 4886049,
    3849761, 2761264, 1757579, 662018, 3819875]
/-- Ordered certificate data `quadCut2r1x0_cuts_t2` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t2 : List Nat :=
  [4849795, 2622592, 2703491, 767489, 3737092, 772618, 640450, 1791200, 742789, 740741]
/-- Ordered certificate data `quadCut2r1x0_cuts_t3` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t3 : List Nat :=
  [430176, 2752643, 1824298, 3885472, 2459872, 134669]
/-- Ordered certificate data `quadCut2r1x0_cuts_t4` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t4 : List Nat :=
  [2163909, 690630, 2433152, 1616001, 2427328, 3713473, 1444290, 534980, 1616324, 3719620,
    4852899, 708704, 688225, 3854560, 3821001]
/-- Ordered certificate data `quadCut2r1x0_cuts_t5` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t5 : List Nat :=
  [131522, 1345961, 2630189, 2852131, 2866697, 540173, 3806368, 1315109, 673156, 564676, 673220,
    5745121, 708832, 428418, 2558434, 5949734, 607657]
/-- Ordered certificate data `quadCut2r1x0_cuts_t6` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t6 : List Nat := [2559302,430274,606305,2630051,592993]
/-- Ordered certificate data `quadCut2r1x0_cuts_t7` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t7 : List Nat :=
  [199974, 2299174, 2588898, 5931234, 2800866, 131491, 4897222, 497922, 4818177, 741638]
/-- Ordered certificate data `quadCut2r1x0_cuts_t8` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t8 : List Nat :=
  [2164165, 132549, 2497665, 5840001, 2699393, 232768, 640485, 4856290, 394721, 4797733]
/-- Ordered certificate data `quadCut2r1x0_cuts_t9` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t9 : List Nat := [461985,2527653,2862400,692288,775232]
/-- Ordered certificate data `quadCut2r1x0_cuts_t10` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t10 : List Nat :=
  [232737, 1381834, 2634254, 2862634, 2628032, 766474, 721191, 740647, 740711, 5645570, 641155,
    1412550, 3770563, 2528513, 464225, 742858, 4901317]
/-- Ordered certificate data `quadCut2r1x0_cuts_t11` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t11 : List Nat :=
  [3347653, 595237, 1778914, 2467043, 1545505, 3876130, 2397475, 1778983, 763175, 3922215, 597056,
    641120, 3786883, 4821184, 2772425]
/-- Ordered certificate data `quadCut2r1x0_cuts_t12` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t12 : List Nat :=
  [2727136, 461920, 1655341, 2364547, 3851587, 134666]
/-- Ordered certificate data `quadCut2r1x0_cuts_t13` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t13 : List Nat :=
  [4824288, 705037, 2872544, 2857187, 3840519, 539138, 741665, 607590, 1655939, 673126]
/-- Ordered certificate data `quadCut2r1x0_cuts_t14` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t14 : List Nat :=
  [1611936, 4396288, 3479712, 3480096, 3512864, 3516960, 2431525, 3578408, 674339, 3748386,
    1712675, 4788770, 2771492, 2400804, 2400644, 3414564, 2398756, 623648, 303235, 399905, 197664,
    5906563, 1712676, 590371, 262692, 1677856, 5576960, 2431237, 4556288, 3480104, 762404, 673923,
    3853696, 1689995, 624129, 2731568]
/-- Ordered certificate data `quadCut2r1x0_cuts_t15` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t15 : List Nat := [67118,2729187,2600098,2600226]
/-- Ordered certificate data `quadCut2r1x0_cuts_t16` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t16 : List Nat :=
  [337286, 5376197, 133509, 133580, 1679783, 638243, 2360880, 2360834]
/-- Ordered certificate data `quadCut2r1x0_cuts_t17` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t17 : List Nat :=
  [738594, 740645, 4327881, 269859, 762403, 2793004, 2793008, 1278339, 269827]
/-- Ordered certificate data `quadCut2r1x0_cuts_t18` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t18 : List Nat :=
  [738753, 673222, 5410249, 2687531, 2687536, 1278304, 360992, 536096, 360960]
/-- Ordered certificate data `quadCut2r1x0_cuts_t19` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t19 : List Nat :=
  [337253, 4361413, 167270, 167273, 1715524, 668096, 2464257, 2464304]
/-- Ordered certificate data `quadCut2r1x0_cuts_t20` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t20 : List Nat :=
  [725189, 99813, 3873987, 1442976, 3705350, 199174, 563718, 530959, 3719695, 2628143, 2628134,
    2630116, 1581545, 1577251, 3740163, 606723, 5837123, 3740170, 1787075, 4294085, 460334,
    729478, 429317, 3886470, 3444165, 623910, 2821580, 631174, 3314018, 561510, 627046, 266786,
    3314050, 168331, 1249835, 2561452, 1511980, 201260]
/-- Ordered certificate data `quadCut2r1x0_cuts_t21` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t21 : List Nat :=
  [2822568, 2631213, 1216800, 134597, 2396453, 3280297, 5377481, 2231757, 4493865, 2362660,
    557152, 2770275, 725253, 2231589]
/-- Ordered certificate data `quadCut2r1x0_cuts_t22` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t22 : List Nat :=
  [2657770, 2861610, 1149379, 2462151, 3280201, 4328905, 2231754, 2428358, 134438, 4525614,
    560614, 728160, 2837888, 2231750]
/-- Ordered certificate data `quadCut2r1x0_cuts_t23` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_t23 : List Nat :=
  [1546435, 560325, 200966, 3702944, 165381, 722437, 3872261, 2852389, 755208, 3922440, 2852392,
    2862343, 3837453, 1813960, 1805760, 3837440, 775680, 5934496, 3246433, 2525546, 1478187,
    99883, 3246465, 100747, 1148460, 3818853, 658821, 724357, 364065, 1787040, 463334, 4395302,
    568677, 432681, 666981, 3707241, 661957, 3477798]

private theorem ok_t0 : validCell 18 24 moves L1 L2 0 0 quadCut2r1x0_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 0 1 quadCut2r1x0_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 0 2 quadCut2r1x0_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 0 3 quadCut2r1x0_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 0 4 quadCut2r1x0_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 0 5 quadCut2r1x0_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 0 6 quadCut2r1x0_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 0 7 quadCut2r1x0_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 0 8 quadCut2r1x0_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 0 9 quadCut2r1x0_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 0 10 quadCut2r1x0_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 0 11 quadCut2r1x0_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 0 12 quadCut2r1x0_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 0 13 quadCut2r1x0_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 0 14 quadCut2r1x0_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 0 15 quadCut2r1x0_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 0 16 quadCut2r1x0_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 0 17 quadCut2r1x0_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 0 18 quadCut2r1x0_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 0 19 quadCut2r1x0_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 0 20 quadCut2r1x0_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 0 21 quadCut2r1x0_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 0 22 quadCut2r1x0_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 0 23 quadCut2r1x0_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x0_cuts_r1_x0` for the quad cut2r1x0 case. -/
noncomputable def quadCut2r1x0_cuts_r1_x0 : List (List Nat) :=
  [quadCut2r1x0_cuts_t0, quadCut2r1x0_cuts_t1, quadCut2r1x0_cuts_t2, quadCut2r1x0_cuts_t3,
    quadCut2r1x0_cuts_t4, quadCut2r1x0_cuts_t5, quadCut2r1x0_cuts_t6, quadCut2r1x0_cuts_t7,
    quadCut2r1x0_cuts_t8, quadCut2r1x0_cuts_t9,
    quadCut2r1x0_cuts_t10, quadCut2r1x0_cuts_t11, quadCut2r1x0_cuts_t12, quadCut2r1x0_cuts_t13,
      quadCut2r1x0_cuts_t14, quadCut2r1x0_cuts_t15, quadCut2r1x0_cuts_t16, quadCut2r1x0_cuts_t17,
      quadCut2r1x0_cuts_t18,
    quadCut2r1x0_cuts_t19, quadCut2r1x0_cuts_t20, quadCut2r1x0_cuts_t21, quadCut2r1x0_cuts_t22,
      quadCut2r1x0_cuts_t23]

theorem cut_r1_x0 : validRepRound 18 24 moves L1 L2 0 quadCut2r1x0_cuts_r1_x0 = true := by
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
