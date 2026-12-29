/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x6 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x6_cuts_t0` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t0 : List Nat :=
  [2362860, 2704875, 2657771, 3739115, 3746283, 267756, 467429, 2395629, 2699757, 605569, 368135,
    2496045, 3446178, 2397741, 1447040, 3544484, 5510529, 529793, 3481985, 532865, 534913,
    3713419, 2664940, 4394471, 3575271, 2431204, 4626660, 2533604, 2533860, 2533732, 4630887,
    3582443]
/-- Ordered certificate data `quadCut1r1x6_cuts_t1` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t1 : List Nat :=
  [233669, 4698369, 3541253, 630181, 4786535, 3448256, 2599169, 2467264, 632993]
/-- Ordered certificate data `quadCut1r1x6_cuts_t2` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t2 : List Nat :=
  [2465292, 232960, 1478156, 5512714, 4295180, 4426252, 437772, 429284, 1147360, 1638880, 3739104,
    231946, 264714, 2328965, 2361738, 100680, 1313292, 1548449, 5742977, 2597253, 2596229, 491781,
    268673, 499073, 631173, 630149, 3784069, 233994, 266762, 595072, 2591075, 1378791, 1485287,
    262369, 2359681, 2589057, 590209, 2597258, 2360705, 591233]
/-- Ordered certificate data `quadCut1r1x6_cuts_t3` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t3 : List Nat :=
  [133445, 2363717, 462351, 493957, 506245, 401729, 1444234, 2597255, 268682, 401802, 399750,
    1380645, 430501, 1378597, 3574053, 1479045, 3648768, 266722, 4497889, 3643786, 500106, 504202]
/-- Ordered certificate data `quadCut1r1x6_cuts_t4` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t4 : List Nat :=
  [4628873, 2531619, 472355, 2559270, 472162, 2528643, 3741062, 2695558, 492772, 492804, 492807,
    2720996, 638180, 638372, 638375, 497127]
/-- Ordered certificate data `quadCut1r1x6_cuts_t5` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t5 : List Nat :=
  [3681669, 398532, 3747205, 2468004, 404867, 624800, 1381602, 371017, 371013, 600389, 601413,
    1643746, 2697442, 3479010, 469519, 2688357, 370982, 371014, 3645670]
/-- Ordered certificate data `quadCut1r1x6_cuts_t6` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t6 : List Nat :=
  [4794858, 629957, 630213, 630214, 2596037, 638149, 625957, 638309, 638310, 2697696, 607712,
    2659812, 607296, 2690368, 3575108, 2533700]
/-- Ordered certificate data `quadCut1r1x6_cuts_t7` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t7 : List Nat :=
  [533824, 3548487, 3581255, 2400486, 527556, 1313954, 303596, 303495, 434567, 435591, 1477794,
    2531490, 3411234, 565801, 495843, 2530727, 303492, 303588, 3778724]
/-- Ordered certificate data `quadCut1r1x6_cuts_t8` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t8 : List Nat :=
  [641056, 641280, 2698497, 641281, 533763, 639235, 1682913, 4495843, 2726371, 2725984, 2633064,
    201888, 464035, 4664577, 3611109, 2692256, 5836192, 367873, 597249, 593280, 2695553, 624901,
    2466273, 604192, 3782817, 604416, 466177, 3782913, 2734341, 593184, 1515009, 1515016, 538885,
    495878, 625960, 468461, 302508, 2636097, 529731, 3511690, 3516876, 1512938, 2430444, 1378689,
    2566689, 1349024, 2721921, 2566465, 633888, 1419712, 1377736, 1411457, 3616129, 329025,
    626017, 1215975, 331297, 3771556, 3246628, 5770368, 2629796, 597420, 2692421, 232772, 2687169,
    2693441, 1442017]
/-- Ordered certificate data `quadCut1r1x6_cuts_t9` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t9 : List Nat :=
  [536673, 5643457, 531649, 3742913, 4731073, 536771, 590880, 566697, 529601, 4564361, 562598,
    566688, 5778497, 3648770, 2630753, 3642630, 368064, 606306, 2687265]
/-- Ordered certificate data `quadCut1r1x6_cuts_t10` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t10 : List Nat :=
  [2526435, 5674339, 3703079, 560352, 98531, 4555040, 404928, 2532801, 4761025, 2588768, 504929,
    2588960, 1549601, 504256, 505281, 505283, 3548621, 2400584, 396672, 2666881, 2395530, 2362697,
    1609097, 3718369, 1315137, 2662913, 1412451, 2592961, 2662785, 500833, 1351939, 1318344,
    1347905, 3712321, 269697, 1215781, 497057, 267777, 3642598, 3314182, 2533697, 431427, 296385,
    427457, 2434337, 496071, 570465, 558529, 3718593, 570819, 2670023, 431587, 1607201, 1607214,
    569799, 625092, 497134, 568681, 361834, 1579169, 2529409, 2523521, 2526599, 165254, 427370,
    5641411, 2500838]
/-- Ordered certificate data `quadCut1r1x6_cuts_t11` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t11 : List Nat :=
  [536608, 5779585, 470371, 462180, 4564458, 470507, 396417, 394369, 3572865, 433249, 536704,
    5768321, 5645377, 3777986, 2501664, 3771844, 438336, 296195, 2529761]
/-- Ordered certificate data `quadCut1r1x6_cuts_t12` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t12 : List Nat :=
  [165411, 5375530, 595141, 1250595, 3577123, 1480995, 2393642, 599594, 4362794, 1644074, 5572140,
    429251, 1315109, 2724256, 1646885, 132652, 332332, 2229575, 3477898, 168396, 1380906, 1681633,
    5876033, 2730311, 2721095, 328001, 623937, 629191, 502087, 492871, 3784007, 67116, 330284,
    2432321, 433473, 333985, 2431297, 432449, 2726209, 3778954]
/-- Ordered certificate data `quadCut1r1x6_cuts_t13` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t13 : List Nat :=
  [562729, 2427271, 133511, 627015, 640327, 534913, 1577354, 2730309, 328074, 534922, 524612,
    592231, 1313255, 1315303, 1640775, 3740135, 3777987, 330018, 4565281, 2720138, 633226, 639370]
/-- Ordered certificate data `quadCut1r1x6_cuts_t14` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t14 : List Nat :=
  [2635113, 3511657, 567591, 331081, 2528681, 2569641, 3610025, 2531753, 3478857, 2625035,
    3509602, 2461195, 1576131, 3673446, 636225, 296485, 3613001, 2564522, 3408069, 4784325,
    3743941, 4792741, 2695590, 3740965, 2695593, 5407013, 2695462, 5573953, 396609, 3481921,
    401729, 403777]
/-- Ordered certificate data `quadCut1r1x6_cuts_t15` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t15 : List Nat :=
  [66788, 4624805, 4833729, 492903, 3674567, 2467075, 3507459, 2728385, 499937]
/-- Ordered certificate data `quadCut1r1x6_cuts_t16` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t16 : List Nat :=
  [4731203, 2528643, 1578371, 2535811, 4732291, 3683690, 606528, 2535553, 533824, 3748394,
    1578307, 3675530, 2621827, 393708, 2692650, 3682794, 3682796, 3544618, 537988, 529506,
    2494956, 4592175, 1480003, 3577223, 1480074, 133569, 166435, 166446, 1545379, 2535818, 638177,
    2733383, 2725319, 2261479, 3774692, 3643620, 505159, 165986, 3781860, 4757989, 3782116,
    2733543, 2725255]
/-- Ordered certificate data `quadCut1r1x6_cuts_t17` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t17 : List Nat :=
  [526499, 2263267, 5838211, 3740899, 2263427, 2263431, 2692487, 5838275, 2692551, 1643980,
    2736289, 5870979, 3312076, 597479, 3779011, 332898, 333250, 333889, 1517666, 5406949]
/-- Ordered certificate data `quadCut1r1x6_cuts_t18` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t18 : List Nat := [5872042,496867,470464,570819]
/-- Ordered certificate data `quadCut1r1x6_cuts_t19` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t19 : List Nat := [2523267,4633028,5636548,3578340]
/-- Ordered certificate data `quadCut1r1x6_cuts_t20` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t20 : List Nat := [566531,604416,5734795,625824]
/-- Ordered certificate data `quadCut1r1x6_cuts_t21` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t21 : List Nat := [5773574,2693312,4800774,3735846]
/-- Ordered certificate data `quadCut1r1x6_cuts_t22` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t22 : List Nat :=
  [3683852, 5845312, 404867, 438659, 2703680, 5779840, 2703553, 602438, 1445184, 2690368, 2496832,
    2634057, 1445248, 2634121, 2493834, 2526732, 3673612, 530761, 3748268, 396352, 3672393,
    4721161, 133377, 3738949, 1641856, 1641866, 134656, 134664, 1674464, 3752330, 638113, 2592005,
    2702725, 2297125, 2588869, 2719941, 641413, 134208, 4653351, 2592069, 2702533, 2702629,
    3751206]
/-- Ordered certificate data `quadCut1r1x6_cuts_t23` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_t23 : List Nat :=
  [397536, 2231456, 5672256, 3574944, 5672192, 2526469, 2231616, 2231621, 2526533, 1477960,
    2601185, 5737792, 2231624, 427301, 265280, 3645696, 265474, 1613888, 262209, 4394213]

private theorem ok_t0 : validCell 18 20 moves L1 L2 6 0 quadCut1r1x6_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 6 1 quadCut1r1x6_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 6 2 quadCut1r1x6_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 6 3 quadCut1r1x6_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 6 4 quadCut1r1x6_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 6 5 quadCut1r1x6_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 6 6 quadCut1r1x6_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 6 7 quadCut1r1x6_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 6 8 quadCut1r1x6_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 6 9 quadCut1r1x6_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 6 10 quadCut1r1x6_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 6 11 quadCut1r1x6_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 6 12 quadCut1r1x6_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 6 13 quadCut1r1x6_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 6 14 quadCut1r1x6_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 6 15 quadCut1r1x6_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 6 16 quadCut1r1x6_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 6 17 quadCut1r1x6_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 6 18 quadCut1r1x6_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 6 19 quadCut1r1x6_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 6 20 quadCut1r1x6_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 6 21 quadCut1r1x6_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 6 22 quadCut1r1x6_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 6 23 quadCut1r1x6_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x6_cuts_r1_x6` for the quad cut1r1x6 case. -/
noncomputable def quadCut1r1x6_cuts_r1_x6 : List (List Nat) :=
  [quadCut1r1x6_cuts_t0, quadCut1r1x6_cuts_t1, quadCut1r1x6_cuts_t2, quadCut1r1x6_cuts_t3,
    quadCut1r1x6_cuts_t4, quadCut1r1x6_cuts_t5, quadCut1r1x6_cuts_t6, quadCut1r1x6_cuts_t7,
    quadCut1r1x6_cuts_t8, quadCut1r1x6_cuts_t9,
    quadCut1r1x6_cuts_t10, quadCut1r1x6_cuts_t11, quadCut1r1x6_cuts_t12, quadCut1r1x6_cuts_t13,
      quadCut1r1x6_cuts_t14, quadCut1r1x6_cuts_t15, quadCut1r1x6_cuts_t16, quadCut1r1x6_cuts_t17,
      quadCut1r1x6_cuts_t18,
    quadCut1r1x6_cuts_t19, quadCut1r1x6_cuts_t20, quadCut1r1x6_cuts_t21, quadCut1r1x6_cuts_t22,
      quadCut1r1x6_cuts_t23]

theorem cut_r1_x6 : validRepRound 18 20 moves L1 L2 6 quadCut1r1x6_cuts_r1_x6 = true := by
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
