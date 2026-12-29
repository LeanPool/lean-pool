/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x11 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x11_cuts_t0` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t0 : List Nat := [3408417,559432,133381]
/-- Ordered certificate data `quadCut1r1x11_cuts_t1` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t1 : List Nat :=
  [2589099, 3717665, 2556455, 2163079, 3713188, 500994, 501282, 501288, 2363845, 3670539, 2622000,
    2621984, 2626096, 2699779, 393440, 2621472, 2628129, 5767713, 2728320, 3784198, 2723144,
    164198, 4789610, 2603394, 4525510, 1550790, 1685962, 2603468, 2738305, 3750244, 3605796,
    5711140, 623940, 2687329, 1515873, 1344932, 3651649, 2670050, 3639790, 3718628, 1378596,
    3647940, 198155, 493024, 394763, 605665, 3582180, 3646948, 2688129]
/-- Ordered certificate data `quadCut1r1x11_cuts_t2` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t2 : List Nat :=
  [1313228, 1378764, 4530636, 5841422, 3753288, 502849, 1615109, 596260, 3550403, 2601318,
    1583494, 3741028, 2632134, 2699691, 633220, 1520040, 2734536, 1575372, 625100, 2630092,
    3751106, 605730, 592423, 570825, 2700745, 1656302, 2700584, 263457, 591009, 1552643, 1650947,
    1654019, 2562376, 3750216, 2734408, 3787080, 4393413, 538887, 3713517]
/-- Ordered certificate data `quadCut1r1x11_cuts_t3` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t3 : List Nat :=
  [460896, 2197826, 526659, 3541474, 526819, 2459712, 1345632, 1115234, 2294882, 1345634, 301154,
    3344706, 3344707, 3615840, 3749984, 592194, 1278017, 3443010, 460066, 602406, 394658, 460194,
    396713, 134506, 3744864, 3744866, 600387, 592195, 3736674]
/-- Ordered certificate data `quadCut1r1x11_cuts_t4` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t4 : List Nat := [3410432,393544,33094]
/-- Ordered certificate data `quadCut1r1x11_cuts_t5` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t5 : List Nat :=
  [1311081, 1343849, 4497769, 5743147, 2601288, 601184, 1452358, 536971, 3685771, 1552811,
    2637194, 266624, 495808, 1621314, 1654082, 1656130, 3771720, 2603336, 3782984, 2735432,
    4292966, 636231, 2500077, 2734442, 1474921, 459113, 494980, 3714210, 2704837, 1484069,
    2532709, 3644868, 2670062, 468260, 1689066, 3751075, 605699, 492039, 2531689]
/-- Ordered certificate data `quadCut1r1x11_cuts_t6` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t6 : List Nat :=
  [2689518, 3781120, 2722311, 2162983, 600387, 600579, 600586, 3548356, 2360678, 2699683, 3735979,
    3748260, 3745124, 134702, 1343876, 594337, 561710, 605600, 3679460, 3746212, 3772804, 5876100,
    1380836, 463108, 1685864, 2592896, 3574318, 3574320, 3573296, 2525697, 2670114, 3573792,
    2526720, 5671424, 559329, 2564385, 3750437, 2738467, 2562376, 4495717, 1647973, 2738537,
    231877, 4693448, 2603136, 3784132, 2591168, 3786848, 1679808]
/-- Ordered certificate data `quadCut1r1x11_cuts_t7` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t7 : List Nat :=
  [1214560, 622657, 426242, 2294019, 426402, 3703203, 2457697, 1376321, 1179746, 1376354, 2231394,
    330850, 3244290, 3244291, 3779649, 3783745, 491779, 2592866, 3647553, 2599010, 500994, 491778,
    3473667, 198088, 627075, 572805, 563692, 561635, 627171]
/-- Ordered certificate data `quadCut1r1x11_cuts_t8` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t8 : List Nat := [131623,566823]
/-- Ordered certificate data `quadCut1r1x11_cuts_t9` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t9 : List Nat := [3446120,463041,1418536]
/-- Ordered certificate data `quadCut1r1x11_cuts_t10` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t10 : List Nat := [361953,1409314,1411432,296484,463106]
/-- Ordered certificate data `quadCut1r1x11_cuts_t11` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t11 : List Nat := [563689,2490728]
/-- Ordered certificate data `quadCut1r1x11_cuts_t12` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t12 : List Nat := [403975,67079]
/-- Ordered certificate data `quadCut1r1x11_cuts_t13` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t13 : List Nat := [364960,1411459,1409482,332292,623939]
/-- Ordered certificate data `quadCut1r1x11_cuts_t14` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t14 : List Nat := [3481034,623776,1419658]
/-- Ordered certificate data `quadCut1r1x11_cuts_t15` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t15 : List Nat := [396716,2656714]
/-- Ordered certificate data `quadCut1r1x11_cuts_t16` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t16 : List Nat := [3510566,364998,607782]
/-- Ordered certificate data `quadCut1r1x11_cuts_t17` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t17 : List Nat := [4558283,167330,99787]
/-- Ordered certificate data `quadCut1r1x11_cuts_t18` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t18 : List Nat :=
  [368075, 624097, 624109, 233926, 3516844, 263684, 328996, 2524290, 1213964, 263297, 624100]
/-- Ordered certificate data `quadCut1r1x11_cuts_t19` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t19 : List Nat := []
/-- Ordered certificate data `quadCut1r1x11_cuts_t20` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t20 : List Nat := [3507589,361829,504325]
/-- Ordered certificate data `quadCut1r1x11_cuts_t21` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t21 : List Nat :=
  [366027, 463264, 463341, 266788, 299396, 2625667, 1282601, 266368, 463268, 165221, 3515881]
/-- Ordered certificate data `quadCut1r1x11_cuts_t22` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t22 : List Nat := [4561355,236003,201163]
/-- Ordered certificate data `quadCut1r1x11_cuts_t23` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_t23 : List Nat := []

private theorem ok_t0 : validCell 18 20 moves L1 L2 11 0 quadCut1r1x11_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 11 1 quadCut1r1x11_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 11 2 quadCut1r1x11_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 11 3 quadCut1r1x11_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 11 4 quadCut1r1x11_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 11 5 quadCut1r1x11_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 11 6 quadCut1r1x11_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 11 7 quadCut1r1x11_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 11 8 quadCut1r1x11_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 11 9 quadCut1r1x11_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 11 10 quadCut1r1x11_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 11 11 quadCut1r1x11_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 11 12 quadCut1r1x11_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 11 13 quadCut1r1x11_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 11 14 quadCut1r1x11_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 11 15 quadCut1r1x11_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 11 16 quadCut1r1x11_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 11 17 quadCut1r1x11_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 11 18 quadCut1r1x11_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 11 19 quadCut1r1x11_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 11 20 quadCut1r1x11_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 11 21 quadCut1r1x11_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 11 22 quadCut1r1x11_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 11 23 quadCut1r1x11_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x11_cuts_r1_x11` for the quad cut1r1x11 case. -/
noncomputable def quadCut1r1x11_cuts_r1_x11 : List (List Nat) :=
  [quadCut1r1x11_cuts_t0, quadCut1r1x11_cuts_t1, quadCut1r1x11_cuts_t2, quadCut1r1x11_cuts_t3,
    quadCut1r1x11_cuts_t4, quadCut1r1x11_cuts_t5, quadCut1r1x11_cuts_t6, quadCut1r1x11_cuts_t7,
    quadCut1r1x11_cuts_t8, quadCut1r1x11_cuts_t9,
    quadCut1r1x11_cuts_t10, quadCut1r1x11_cuts_t11, quadCut1r1x11_cuts_t12,
      quadCut1r1x11_cuts_t13, quadCut1r1x11_cuts_t14, quadCut1r1x11_cuts_t15,
      quadCut1r1x11_cuts_t16, quadCut1r1x11_cuts_t17, quadCut1r1x11_cuts_t18,
    quadCut1r1x11_cuts_t19, quadCut1r1x11_cuts_t20, quadCut1r1x11_cuts_t21,
      quadCut1r1x11_cuts_t22, quadCut1r1x11_cuts_t23]

theorem cut_r1_x11 : validRepRound 18 20 moves L1 L2 11 quadCut1r1x11_cuts_r1_x11 = true := by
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
