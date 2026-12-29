/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x3 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x3_cuts_t0` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t0 : List Nat :=
  [2567660, 364040, 134668, 4666912, 2523681, 4666927, 427489, 329089, 470400, 470560, 2565382,
    468454, 465383, 468456, 2567427, 4658438, 4658662, 4733447, 3616264, 464362, 468458, 464394,
    2636298, 3685696, 1687878, 639168, 4832576, 2736448, 3785792, 628930, 3703840, 2655297,
    3711393, 631206, 624160, 539680, 3683360, 572448, 573472, 1585216, 568813, 2565281, 1412515,
    470496, 402912, 537056, 632289]
/-- Ordered certificate data `quadCut1r1x3_cuts_t1` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t1 : List Nat :=
  [2567559, 468163, 1554694, 1573191, 535815, 1516802, 632066, 637186, 1613218, 1507846, 2694242,
    4801634, 2668080, 2669960]
/-- Ordered certificate data `quadCut1r1x3_cuts_t2` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t2 : List Nat :=
  [2529794, 1478148, 1148423, 2297344, 2459143, 2534927, 2559367, 1518983, 4626944, 2534944,
    470567, 5609952, 5675488, 2534880, 2534912, 3615279, 1419751, 1412588, 568615, 1409415,
    492011, 3614211, 5538314, 4653579, 601185, 601345, 2698499, 2567688, 2698760, 2701832,
    2163179, 461291, 2163211, 3211791, 461327, 604419, 1507690, 604675, 2467338, 4666627, 1518851,
    3771457, 527490, 3771713, 2723138, 538114, 639490, 1688073, 5838116, 3413474, 3751427,
    3679753, 1311241, 3645967, 5833185, 2699747, 2163177, 2568675, 2689515, 2466281, 3681769,
    3613186, 2636290, 2669765, 462308, 1510892, 2567660, 538127, 1586240, 1609191, 1586658,
    336361, 535017, 2671119, 3679759, 534658, 1680905, 2729249, 2729473, 537698, 5580003, 331267,
    572804, 5546473, 2671106, 2664975, 5743081, 3679747, 502244, 605668, 4729346, 567812, 540169,
    2598415, 3479010, 3479012, 1311081]
/-- Ordered certificate data `quadCut1r1x3_cuts_t3` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t3 : List Nat :=
  [3582434, 3473953, 1546794, 2595136, 2529824, 604545, 573859, 2492869, 2666659]
/-- Ordered certificate data `quadCut1r1x3_cuts_t4` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t4 : List Nat := [531968]
/-- Ordered certificate data `quadCut1r1x3_cuts_t5` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t5 : List Nat := [2529408]
/-- Ordered certificate data `quadCut1r1x3_cuts_t6` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t6 : List Nat :=
  [2196965, 5672463, 536865, 503268, 2567528, 404936, 3508580, 3508676, 2492868, 2567524, 265281,
    3580066, 1314274, 4623874, 536705, 539778, 2228519, 393573, 1314976, 266528, 1580322, 4460837,
    4530656, 3678697, 1352172, 301451, 5672452, 2360450, 2360610, 2360612, 3605664, 99492,
    2566432, 462117, 3684640, 5508388, 459808, 5777472, 5579042, 4729122, 462337, 3711266,
    3245348, 3605792, 460065, 1312228, 3409385, 2362661, 2624805, 5579045, 2564389, 5775653,
    4729125, 5579241, 330882, 331234, 2426144, 2426148, 2196773, 2557221, 565540, 565732, 2662889,
    565378, 560388, 5808610, 3549248, 2633792, 536641, 3706148, 3547620, 403586, 1312226, 394724,
    4596004, 569828, 3540292]
/-- Ordered certificate data `quadCut1r1x3_cuts_t7` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t7 : List Nat := [3745163,2698762,3447179,1315301]
/-- Ordered certificate data `quadCut1r1x3_cuts_t8` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t8 : List Nat := [565441,631110,2728358,268483,2565217,2500965]
/-- Ordered certificate data `quadCut1r1x3_cuts_t9` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t9 : List Nat :=
  [132615, 4394509, 3343879, 3343883, 2296135, 2394439, 2398535, 640353, 3546400, 469445, 2660871,
    4588772, 2667017, 395652, 564745, 503840, 3743908]
/-- Ordered certificate data `quadCut1r1x3_cuts_t10` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t10 : List Nat :=
  [5704932, 2634017, 4697186, 5605473, 4795489, 2689121, 1585346, 524484, 5708004, 2297060,
    3409026, 1312037, 2634784, 539746, 539939, 565602, 503873, 1443106, 525410, 525603, 263522,
    558434, 263524, 1311076]
/-- Ordered certificate data `quadCut1r1x3_cuts_t11` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t11 : List Nat := [2568420,595041,396583,98695]
/-- Ordered certificate data `quadCut1r1x3_cuts_t12` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t12 : List Nat := [2461131]
/-- Ordered certificate data `quadCut1r1x3_cuts_t13` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t13 : List Nat := [2427339,66059]
/-- Ordered certificate data `quadCut1r1x3_cuts_t14` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t14 : List Nat :=
  [3547650, 3785033, 2621734, 2400546, 3679522, 3678402, 2359590, 2629926, 524806, 3685666,
    500226, 3678722, 3547654, 500233, 3678729, 537090, 1114635, 395790]
/-- Ordered certificate data `quadCut1r1x3_cuts_t15` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t15 : List Nat := [328065,1445127,1281447,400611,1449383]
/-- Ordered certificate data `quadCut1r1x3_cuts_t16` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t16 : List Nat :=
  [3785792, 561666, 627232, 624160, 1581317, 1583365, 1583367]
/-- Ordered certificate data `quadCut1r1x3_cuts_t17` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t17 : List Nat :=
  [4654464, 2557319, 3545511, 2459872, 2460032, 5605767, 4556160, 1518984, 4695300, 3685636,
    370022, 3649732, 4698243, 3649731, 3649796, 2601222, 5308640, 1409344, 362816, 362890,
    3550592, 1409536, 622656, 1311205, 3678693, 524808, 497126, 398795, 557216, 65898, 1114539,
    2737667, 5546503, 1582597, 533007, 524837, 533029, 2630191, 2736643, 504192, 1552769, 2693601,
    394788, 1345035]
/-- Ordered certificate data `quadCut1r1x3_cuts_t18` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t18 : List Nat :=
  [2530402, 3615776, 462048, 470177, 1513889, 2295201, 3616128, 4730945, 3747905, 4800577,
    3682593, 3682594, 2687457, 368001, 1655305, 2621734, 5833193, 524806, 524809, 590345, 3736079,
    393409, 404675, 402790, 2501990, 602625, 393734, 599558, 3748358, 295433, 402625, 4728002,
    5546274, 4728098, 5546338, 4497769, 599553, 3679746, 3679750, 3679753, 2499649, 402626,
    599234, 2501826, 2632898, 2699458, 3752130, 2467170, 3548514, 2501986, 4497602, 368834,
    1581250, 3743938, 303462, 368998, 401922, 3678722, 3682818, 303625, 533001, 303627, 4725954,
    1315106, 528674, 1580390, 266658, 266665, 531718, 1583624, 531816, 3679755, 4659232, 3671105,
    5816833, 465121, 394305, 296481, 3685897, 2637090, 1588738, 3540513, 3671553, 3750977, 525833,
    394529, 2634249, 525601, 1312105, 1344873, 3649826, 3682817]
/-- Ordered certificate data `quadCut1r1x3_cuts_t19` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t19 : List Nat :=
  [432320, 1546432, 505024, 2562432, 65830, 166345, 360902, 360901, 496931, 3574144, 362816,
    2623872, 2635136, 2623882, 230786, 2688354, 2701666, 2704738, 426528, 4792741, 2695595,
    233858, 3310086, 5406915, 65699, 164355, 623970, 2738530, 3769570, 3736839, 2688226, 2738402,
    591106]
/-- Ordered certificate data `quadCut1r1x3_cuts_t20` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t20 : List Nat := [600611]
/-- Ordered certificate data `quadCut1r1x3_cuts_t21` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t21 : List Nat :=
  [472421, 198119, 528932, 262668, 1181228, 2524705, 427534, 132641]
/-- Ordered certificate data `quadCut1r1x3_cuts_t22` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t22 : List Nat :=
  [1481184, 267554, 4462114, 267817, 4731401, 2662690, 4727266, 1574373, 1586338, 5775653,
    3680546]
/-- Ordered certificate data `quadCut1r1x3_cuts_t23` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_t23 : List Nat := []

private theorem ok_t0 : validCell 18 20 moves L1 L2 3 0 quadCut1r1x3_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 3 1 quadCut1r1x3_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 3 2 quadCut1r1x3_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 3 3 quadCut1r1x3_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 3 4 quadCut1r1x3_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 3 5 quadCut1r1x3_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 3 6 quadCut1r1x3_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 3 7 quadCut1r1x3_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 3 8 quadCut1r1x3_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 3 9 quadCut1r1x3_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 3 10 quadCut1r1x3_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 3 11 quadCut1r1x3_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 3 12 quadCut1r1x3_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 3 13 quadCut1r1x3_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 3 14 quadCut1r1x3_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 3 15 quadCut1r1x3_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 3 16 quadCut1r1x3_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 3 17 quadCut1r1x3_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 3 18 quadCut1r1x3_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 3 19 quadCut1r1x3_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 3 20 quadCut1r1x3_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 3 21 quadCut1r1x3_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 3 22 quadCut1r1x3_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 3 23 quadCut1r1x3_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x3_cuts_r1_x3` for the quad cut1r1x3 case. -/
noncomputable def quadCut1r1x3_cuts_r1_x3 : List (List Nat) :=
  [quadCut1r1x3_cuts_t0, quadCut1r1x3_cuts_t1, quadCut1r1x3_cuts_t2, quadCut1r1x3_cuts_t3,
    quadCut1r1x3_cuts_t4, quadCut1r1x3_cuts_t5, quadCut1r1x3_cuts_t6, quadCut1r1x3_cuts_t7,
    quadCut1r1x3_cuts_t8, quadCut1r1x3_cuts_t9,
    quadCut1r1x3_cuts_t10, quadCut1r1x3_cuts_t11, quadCut1r1x3_cuts_t12, quadCut1r1x3_cuts_t13,
      quadCut1r1x3_cuts_t14, quadCut1r1x3_cuts_t15, quadCut1r1x3_cuts_t16, quadCut1r1x3_cuts_t17,
      quadCut1r1x3_cuts_t18,
    quadCut1r1x3_cuts_t19, quadCut1r1x3_cuts_t20, quadCut1r1x3_cuts_t21, quadCut1r1x3_cuts_t22,
      quadCut1r1x3_cuts_t23]

theorem cut_r1_x3 : validRepRound 18 20 moves L1 L2 3 quadCut1r1x3_cuts_r1_x3 = true := by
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
