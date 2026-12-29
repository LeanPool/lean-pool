/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2

/-! # Quad Cut2r1x3 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut2r1x3_cuts_t0` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t0 : List Nat :=
  [592385, 4327681, 2794922, 4628000, 3574312, 4786433, 592424, 723329, 3899683, 3473635, 763241,
    1376771, 753959, 303520, 402956, 1549868, 1451402, 733578, 5940781, 636464, 2801186, 563745,
    1805600, 1442176, 458850, 1644737, 596129, 596165, 590337, 4490729, 4490731, 2392591, 459273,
    3913184, 2733536, 603626]
/-- Ordered certificate data `quadCut2r1x3_cuts_t1` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t1 : List Nat := [730468,164003]
/-- Ordered certificate data `quadCut2r1x3_cuts_t2` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t2 : List Nat :=
  [401636, 504036, 2635232, 531940, 168496, 538084, 3883392, 2329665, 2328034, 470543, 733537,
    471395, 5714443, 2654498, 3376193, 3810633, 1770561, 724033, 2834792, 525794, 5850441, 399908,
    2658626, 1781259, 669989, 661932, 673225, 3907040, 2625828, 504324, 2492708, 3543332, 2494985,
    398884, 2658592, 2664738, 2763042, 1611298, 674345, 1705513, 2759202, 2754050, 4854056,
    2655618, 4595080, 1621282, 1719586, 2753890, 2397313, 2658793]
/-- Ordered certificate data `quadCut2r1x3_cuts_t3` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t3 : List Nat :=
  [3606881, 3606945, 2566571, 4917601, 731563, 2832811, 2873761, 1651107]
/-- Ordered certificate data `quadCut2r1x3_cuts_t4` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t4 : List Nat :=
  [602531, 600492, 628265, 595235, 3746185, 3746217, 2432130, 331938, 5540896, 298240, 606403,
    365859, 634147]
/-- Ordered certificate data `quadCut2r1x3_cuts_t5` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t5 : List Nat :=
  [2431202, 369984, 4564490, 504293, 434656, 2668674, 3548555, 2467339, 2856420, 2855040, 630148,
    2564588, 2466316, 2564620, 3613199, 1809924, 768512, 3614223]
/-- Ordered certificate data `quadCut2r1x3_cuts_t6` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t6 : List Nat :=
  [4624546, 2836868, 1378829, 393572, 571682, 669986, 461092, 659874, 2737474, 461284, 461289,
    622945, 2294211, 4725193, 2629065, 566633, 524649, 370025, 568681, 3550564, 4588011, 1788452,
    3805248, 4624448, 571684, 3575840, 2527297, 561216, 570432, 3814464, 672832, 2770208, 3716258,
    656898, 1616162, 1714466, 640393, 560418, 658722, 570927, 296450, 3810818, 2767362]
/-- Ordered certificate data `quadCut2r1x3_cuts_t7` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t7 : List Nat :=
  [655809, 404737, 5714438, 405000, 3512846, 2397443, 370083, 1486380, 2865670, 466438, 3550734,
    399886, 2502081, 2327776]
/-- Ordered certificate data `quadCut2r1x3_cuts_t8` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t8 : List Nat :=
  [298082, 3775684, 593378, 562736, 1081730, 2856427, 328103, 2796007, 469413, 463237]
/-- Ordered certificate data `quadCut2r1x3_cuts_t9` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t9 : List Nat :=
  [2434571, 2697739, 768228, 594436, 2363916, 4327712, 4360484, 759335, 723240, 362625, 2623617,
    2632833, 1575201, 2623780, 1578276, 2556293]
/-- Ordered certificate data `quadCut2r1x3_cuts_t10` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t10 : List Nat :=
  [2624609, 4851042, 4867433, 99393, 2393153, 2629156, 2830657, 774438, 3818594, 2770211, 3784801,
    765251, 658592, 3818914, 3818921, 2756069, 2361862, 3705350, 2662918, 1721794, 1721801,
    2788837, 2806245, 1771748, 1216804, 666020, 5915712, 741506, 4755744, 659744, 4915428, 669922,
    661033, 3910185, 4764736, 668736, 526465, 526564, 3818722, 2770215, 657696, 1706280, 560418,
    658722, 658793, 2657666, 722049, 4850978, 724099, 3651906, 2764137]
/-- Ordered certificate data `quadCut2r1x3_cuts_t11` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t11 : List Nat :=
  [2162916, 2427400, 4730313, 1786345, 1751495, 699850, 731556, 131588, 1180169, 2363916]
/-- Ordered certificate data `quadCut2r1x3_cuts_t12` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t12 : List Nat :=
  [1641729, 5965313, 2295013, 4818149, 4823269, 690371, 230918, 3377670, 1453475, 394465]
/-- Ordered certificate data `quadCut2r1x3_cuts_t13` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t13 : List Nat :=
  [1781127, 3922464, 1781287, 2468396, 2828844, 2829868, 739712, 1649032, 4528390, 2329094,
    1411590, 2427398, 4958760]
/-- Ordered certificate data `quadCut2r1x3_cuts_t14` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t14 : List Nat := [2527296,2265379]
/-- Ordered certificate data `quadCut2r1x3_cuts_t15` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t15 : List Nat :=
  [5714308, 1511552, 3870848, 3684480, 3881088, 3883136, 404707, 2838049, 4828711, 3886112,
    4833408, 735620, 4935200, 4967969, 2873889, 737568, 740640, 737572, 1585540, 722304, 3772512,
    2731104, 3512579, 4555171, 2458023, 196706, 2463842, 5609699, 197026, 197027, 3512583,
    3545351, 3550471, 2859429, 1380448, 1681504, 2431139, 628899, 1682659, 760229, 3346851,
    1380515, 262563, 3414435, 1677539, 2870816, 1677863, 629283, 2731498, 2329094, 3785252]
/-- Ordered certificate data `quadCut2r1x3_cuts_t16` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t16 : List Nat :=
  [2465288, 165219, 497187, 1641504, 134657, 134689, 1411553, 1414340, 202179, 366052, 593320,
    1384678, 3907845, 1810661, 1314054, 363782, 2851079, 1810695, 3345832, 365828, 365830, 337423,
    201987, 202184]
/-- Ordered certificate data `quadCut2r1x3_cuts_t17` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t17 : List Nat :=
  [393740, 2502157, 2828675, 2632966, 1575173, 2632963, 368899, 1672386, 526533, 1638793, 558436,
    1377444, 567717, 4762053, 567757, 567460, 567716, 329189, 525797, 1575205, 364006, 1419753,
    540139, 2621797, 65893, 3474916, 3474922, 398755, 1214948, 3479012, 2196965, 396451, 371172,
    4587843, 393635, 3539370, 262634, 1640841, 726503, 2727140, 2867760, 164069, 2230560, 2828680,
    725513, 759271, 3901999, 2566671]
/-- Ordered certificate data `quadCut2r1x3_cuts_t18` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t18 : List Nat :=
  [728256, 2727424, 2530336, 2830754, 4934050, 1690023, 1579265, 3818850, 3507561, 3704169,
    5811561, 2627905, 1543662, 131555, 230894, 3899913, 2753065, 236068, 2458916, 1715494,
    2458980, 675042, 672994, 2768162, 4756969, 759273, 6014441]
/-- Ordered certificate data `quadCut2r1x3_cuts_t19` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t19 : List Nat :=
  [759011, 4816928, 437601, 3211691, 2425259, 2801861, 704805, 704806, 198949, 530725, 3681609,
    3212645, 3671401, 4721001, 530789, 199017, 530793, 3343717, 3679718, 1575403, 2688353,
    2427299, 1739271]
/-- Ordered certificate data `quadCut2r1x3_cuts_t20` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t20 : List Nat :=
  [430208, 433280, 396773, 2466022, 368902, 334080, 3479712, 2431237, 337423]
/-- Ordered certificate data `quadCut2r1x3_cuts_t21` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t21 : List Nat :=
  [299365, 2600423, 501095, 436608, 1379713, 2434433, 3778028, 2499045, 495147, 731300, 2428389,
    731621, 2263525, 4926628, 369092, 3408292, 360868, 1781156, 267718, 731620, 263552, 397831,
    404968, 3614081, 5610948]
/-- Ordered certificate data `quadCut2r1x3_cuts_t22` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t22 : List Nat := [3507561,472591,3441890]
/-- Ordered certificate data `quadCut2r1x3_cuts_t23` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_t23 : List Nat := [2556332,3482886,2434408,2365926,3414509]

private theorem ok_t0 : validCell 18 24 moves L1 L2 3 0 quadCut2r1x3_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 24 moves L1 L2 3 1 quadCut2r1x3_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 24 moves L1 L2 3 2 quadCut2r1x3_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 24 moves L1 L2 3 3 quadCut2r1x3_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 24 moves L1 L2 3 4 quadCut2r1x3_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 24 moves L1 L2 3 5 quadCut2r1x3_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 24 moves L1 L2 3 6 quadCut2r1x3_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 24 moves L1 L2 3 7 quadCut2r1x3_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 24 moves L1 L2 3 8 quadCut2r1x3_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 24 moves L1 L2 3 9 quadCut2r1x3_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 24 moves L1 L2 3 10 quadCut2r1x3_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 24 moves L1 L2 3 11 quadCut2r1x3_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 24 moves L1 L2 3 12 quadCut2r1x3_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 24 moves L1 L2 3 13 quadCut2r1x3_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 24 moves L1 L2 3 14 quadCut2r1x3_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 24 moves L1 L2 3 15 quadCut2r1x3_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 24 moves L1 L2 3 16 quadCut2r1x3_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 24 moves L1 L2 3 17 quadCut2r1x3_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 24 moves L1 L2 3 18 quadCut2r1x3_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 24 moves L1 L2 3 19 quadCut2r1x3_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 24 moves L1 L2 3 20 quadCut2r1x3_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 24 moves L1 L2 3 21 quadCut2r1x3_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 24 moves L1 L2 3 22 quadCut2r1x3_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 24 moves L1 L2 3 23 quadCut2r1x3_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut2r1x3_cuts_r1_x3` for the quad cut2r1x3 case. -/
noncomputable def quadCut2r1x3_cuts_r1_x3 : List (List Nat) :=
  [quadCut2r1x3_cuts_t0, quadCut2r1x3_cuts_t1, quadCut2r1x3_cuts_t2, quadCut2r1x3_cuts_t3,
    quadCut2r1x3_cuts_t4, quadCut2r1x3_cuts_t5, quadCut2r1x3_cuts_t6, quadCut2r1x3_cuts_t7,
    quadCut2r1x3_cuts_t8, quadCut2r1x3_cuts_t9,
    quadCut2r1x3_cuts_t10, quadCut2r1x3_cuts_t11, quadCut2r1x3_cuts_t12, quadCut2r1x3_cuts_t13,
      quadCut2r1x3_cuts_t14, quadCut2r1x3_cuts_t15, quadCut2r1x3_cuts_t16, quadCut2r1x3_cuts_t17,
      quadCut2r1x3_cuts_t18,
    quadCut2r1x3_cuts_t19, quadCut2r1x3_cuts_t20, quadCut2r1x3_cuts_t21, quadCut2r1x3_cuts_t22,
      quadCut2r1x3_cuts_t23]

theorem cut_r1_x3 : validRepRound 18 24 moves L1 L2 3 quadCut2r1x3_cuts_r1_x3 = true := by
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
