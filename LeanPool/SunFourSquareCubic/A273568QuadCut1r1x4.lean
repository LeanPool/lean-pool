/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x4 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x4_cuts_t0` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t0 : List Nat :=
  [641318, 1417707, 560485, 560613, 560619, 5836267, 5850603, 2704867, 3509739, 462251, 4294123,
    601539, 2593058, 4827427, 534857, 539977, 639305, 534953, 3680682, 495970, 460294, 2625826,
    1581474, 538917, 469418, 539941, 3739051, 2690541, 591339, 100713, 461161, 462185, 427499,
    559594, 2163112, 4795848, 626118, 5874117, 429376, 363968, 5611970, 2630085, 3514926, 368802,
    369157, 3514914, 3514917, 1581506, 429478, 4293987, 4654435, 2559331, 433509, 4733475,
    2559203, 462183]
/-- Ordered certificate data `quadCut1r1x4_cuts_t1` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t1 : List Nat :=
  [393608, 1446273, 567712, 398561, 328006, 328102, 2704777, 2535649, 3769638, 3775782, 230822,
    4621735, 558503, 3571937, 426273, 426279, 458977, 3618017, 427303, 591399, 4827552, 2365901,
    1678632, 230720, 230726, 230728, 2432422, 1508874, 3415501, 637344, 2162720, 428257, 3574305,
    428583, 1618432, 438816, 393602, 5575202, 3543586, 438370, 299302, 3543202, 3379746, 232930,
    2494917, 2495013, 3618016, 427232, 3605728, 230560, 537889, 427360, 3573095]
/-- Ordered certificate data `quadCut1r1x4_cuts_t2` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t2 : List Nat := [564711,1687904,1577410]
/-- Ordered certificate data `quadCut1r1x4_cuts_t3` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t3 : List Nat :=
  [2502082, 3545313, 2432195, 630311, 232939, 333157, 2399723, 5780705, 2729511, 1446274, 3481030,
    637223, 2736450, 637255, 637257, 503275, 2736448, 1687904, 529633, 538976, 2468099, 1453440,
    634240, 2732416, 401504, 264741, 565797, 5376549, 4756005, 2231458, 1478754, 1478818, 3575971,
    2362912, 560677, 5677614, 4623719]
/-- Ordered certificate data `quadCut1r1x4_cuts_t4` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t4 : List Nat :=
  [1575465, 2164259, 1673769, 2565443, 525475, 492805, 599202, 604322, 599557]
/-- Ordered certificate data `quadCut1r1x4_cuts_t5` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t5 : List Nat := [2565443,298147,298307,296261,298309]
/-- Ordered certificate data `quadCut1r1x4_cuts_t6` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t6 : List Nat := [641574,4726018]
/-- Ordered certificate data `quadCut1r1x4_cuts_t7` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t7 : List Nat := [625093,4459978,3409157]
/-- Ordered certificate data `quadCut1r1x4_cuts_t8` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t8 : List Nat :=
  [496130, 1550857, 1380874, 496138, 591375, 1550665, 2601057, 5741100, 1481132, 4631911, 3583403,
    3344547, 638247, 2600295, 2602343, 3781991, 638311, 492905, 638313, 2734505, 503271, 361963,
    394731, 493035, 1453547, 503275, 504299, 3506536, 200965, 459176, 2458027, 493929, 459170,
    2228648, 2298280, 463272, 465320, 2597249, 2365832, 197160, 3342893, 2591079, 498144, 461161,
    505920, 1554784, 5738912, 458882, 491650, 505986, 229794, 99780, 98820, 99844, 99854, 492066,
    2637226, 2491937, 493989, 464261, 2359688, 3544623, 1686922]
/-- Ordered certificate data `quadCut1r1x4_cuts_t9` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t9 : List Nat :=
  [394305, 361890, 1409416, 4686081, 362690, 65824, 295331]
/-- Ordered certificate data `quadCut1r1x4_cuts_t10` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t10 : List Nat :=
  [528739, 525408, 2591906, 3673252, 2467077, 437667, 2467237, 2524258, 2196866, 303496, 435619,
    1541477, 2396584, 4559272, 3609000, 3614120, 3616168, 295469, 4492844, 2359752, 1314252,
    560588, 565708, 3506632, 360909, 4654408, 132545, 3704334, 1616326, 2359822, 264641, 3712556,
    4428038, 5735876, 2592196, 230854, 33284, 2130446, 229902, 3409422, 2366990, 558534, 2262272,
    1213888, 3704360, 165254]
/-- Ordered certificate data `quadCut1r1x4_cuts_t11` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t11 : List Nat :=
  [2491777, 5604513, 568709, 569733, 3705253, 2656813, 5604769, 1411493, 3514792, 5677480,
    5680552, 5669288, 360936, 3539330, 1409442, 528934, 559557, 3714501, 65964, 5605537, 1114661,
    1606181, 3649003, 640416, 623016, 634280, 634283, 437675, 262600, 360904, 360909, 364008,
    3509741, 33220, 2490628, 2665921, 2656715, 434695, 360706, 2523554, 100899, 494690, 3509345,
    4686082, 1417281, 1485889, 66082, 65890, 2163243, 559659, 362853, 5734946, 66083, 297509,
    566821, 3705093, 2656808, 368896, 499970, 1609231, 568579]
/-- Ordered certificate data `quadCut1r1x4_cuts_t12` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t12 : List Nat :=
  [3510497, 3752357, 592296, 2529574, 197923, 3343907, 2628131, 1382691, 329251, 436585, 3516963,
    167467, 331307, 4528291, 4565155, 1382693, 3516965, 166435, 4295015, 3211811, 2590947,
    3508706, 2198031, 1245248, 4259938, 3509770, 2460175, 3509775, 2197992, 362984, 2198024,
    1248780, 1379818, 201089, 3510529, 426379, 435562, 4754794, 3716458, 100679, 100714, 428394,
    1148129, 2196807, 3506723, 607557, 592199, 559466, 331079]
/-- Ordered certificate data `quadCut1r1x4_cuts_t13` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t13 : List Nat := [3714274,165158]
/-- Ordered certificate data `quadCut1r1x4_cuts_t14` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t14 : List Nat :=
  [560290, 3741027, 5776812, 5846442, 165219, 33123, 361002]
/-- Ordered certificate data `quadCut1r1x4_cuts_t15` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t15 : List Nat :=
  [600483, 525869, 3479972, 333161, 2297316, 4394474, 2299370, 2299209, 334148, 234857]
/-- Ordered certificate data `quadCut1r1x4_cuts_t16` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t16 : List Nat :=
  [460164, 460292, 460300, 166050, 4620773, 596494, 5376453, 1247685, 596484, 4620772, 4497861,
    4493765, 5308837, 3279173, 2525346, 363021, 428357, 66981, 428578, 428581, 2662564]
/-- Ordered certificate data `quadCut1r1x4_cuts_t17` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t17 : List Nat :=
  [200769, 168481, 1249825, 202273, 201250, 268747, 3512744, 2525216, 431649, 428321, 2230821,
    3212709, 2327904, 565412, 1378852, 3752388, 3676676]
/-- Ordered certificate data `quadCut1r1x4_cuts_t18` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t18 : List Nat := [2631181,2398728]
/-- Ordered certificate data `quadCut1r1x4_cuts_t19` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t19 : List Nat :=
  [197068, 2565448, 2668033, 3516942, 2556232, 2602337]
/-- Ordered certificate data `quadCut1r1x4_cuts_t20` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t20 : List Nat :=
  [535017, 633126, 2631974, 3674665, 627241, 639529, 2738505, 2460076, 2526305, 366881, 432417,
    262435, 298475, 536065, 2599333, 2593061, 2599205, 2599337, 3778985, 3784105, 2593029, 506339,
    1554917, 638281, 2637093, 571680, 2655523, 557472, 3473860, 539145, 3637507, 99786, 5574090,
    525833, 1542241, 1588769, 2491520, 65667, 4751779, 2589128, 2196611, 2130212, 557600, 3703341,
    491944, 4824491, 2661920, 557603, 2669927, 572903, 572907, 2526689, 2526433, 3583201, 4626529,
    3575012, 2592260, 2228321, 534945, 303300, 265444, 5677284]
/-- Ordered certificate data `quadCut1r1x4_cuts_t21` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t21 : List Nat :=
  [1689794, 3682791, 3545581, 630176, 2660768, 399840, 4587584, 1606058, 3708429, 5439904,
    2566496, 562496, 2664800, 2668896]
/-- Ordered certificate data `quadCut1r1x4_cuts_t22` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t22 : List Nat :=
  [337411, 300586, 599594, 3313993, 632035, 632163, 633187, 2701474, 298499, 331267, 557347,
    66953, 2425954, 624003, 2196868, 492642, 501858, 3245443, 1681827, 3769730, 633250, 623714,
    632930, 4565089, 4490627, 328867, 1542435, 2723872, 2130212, 65987, 3211683, 4489635, 65997,
    622848, 4694307, 3408322, 3443235, 297517, 1179969, 2195785, 3643848, 632130, 1081408,
    1377474, 2593064, 2130048, 3637507, 230594, 4529346, 262658, 262670, 2366990, 262434, 459008,
    637184, 2556200, 2495817, 398595, 1621483, 3314152, 497130, 2229800, 3313991, 168423, 2265578,
    3741162, 1515744, 263398, 3409382, 263655, 500004]
/-- Ordered certificate data `quadCut1r1x4_cuts_t23` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_t23 : List Nat :=
  [402658, 2398695, 5511661, 1248741, 1245602, 5636546, 2499010, 399815, 4391373, 3580450,
    1317410, 1481250, 2722246, 2361798, 2728390, 1618081, 500161]

private theorem ok_t0 : validCell 18 20 moves L1 L2 4 0 quadCut1r1x4_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 4 1 quadCut1r1x4_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 4 2 quadCut1r1x4_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 4 3 quadCut1r1x4_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 4 4 quadCut1r1x4_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 4 5 quadCut1r1x4_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 4 6 quadCut1r1x4_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 4 7 quadCut1r1x4_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 4 8 quadCut1r1x4_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 4 9 quadCut1r1x4_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 4 10 quadCut1r1x4_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 4 11 quadCut1r1x4_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 4 12 quadCut1r1x4_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 4 13 quadCut1r1x4_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 4 14 quadCut1r1x4_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 4 15 quadCut1r1x4_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 4 16 quadCut1r1x4_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 4 17 quadCut1r1x4_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 4 18 quadCut1r1x4_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 4 19 quadCut1r1x4_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 4 20 quadCut1r1x4_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 4 21 quadCut1r1x4_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 4 22 quadCut1r1x4_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 4 23 quadCut1r1x4_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x4_cuts_r1_x4` for the quad cut1r1x4 case. -/
noncomputable def quadCut1r1x4_cuts_r1_x4 : List (List Nat) :=
  [quadCut1r1x4_cuts_t0, quadCut1r1x4_cuts_t1, quadCut1r1x4_cuts_t2, quadCut1r1x4_cuts_t3,
    quadCut1r1x4_cuts_t4, quadCut1r1x4_cuts_t5, quadCut1r1x4_cuts_t6, quadCut1r1x4_cuts_t7,
    quadCut1r1x4_cuts_t8, quadCut1r1x4_cuts_t9,
    quadCut1r1x4_cuts_t10, quadCut1r1x4_cuts_t11, quadCut1r1x4_cuts_t12, quadCut1r1x4_cuts_t13,
      quadCut1r1x4_cuts_t14, quadCut1r1x4_cuts_t15, quadCut1r1x4_cuts_t16, quadCut1r1x4_cuts_t17,
      quadCut1r1x4_cuts_t18,
    quadCut1r1x4_cuts_t19, quadCut1r1x4_cuts_t20, quadCut1r1x4_cuts_t21, quadCut1r1x4_cuts_t22,
      quadCut1r1x4_cuts_t23]

theorem cut_r1_x4 : validRepRound 18 20 moves L1 L2 4 quadCut1r1x4_cuts_r1_x4 = true := by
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
