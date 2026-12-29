/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x1_cuts_t0` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t0 : List Nat :=
  [165184, 399754, 438664, 1443073, 394593, 2197668, 534976, 526794, 2163136, 2621888, 526784,
    67008, 1378496, 199048, 428424, 432520]
/-- Ordered certificate data `quadCut1r1x1_cuts_t1` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t1 : List Nat :=
  [3381443, 4528323, 2432195, 1379622, 3378659, 231907, 461283, 394403, 394499, 394501, 3739109,
    2559457, 1148001, 5342369, 5342371, 3475907, 4700618, 133609, 3607022, 3477833, 395553,
    361504, 3311151, 296257, 4425060, 2491776, 2491780, 2262410, 296330, 2399428, 337281, 3376324,
    230758, 394720, 394724, 394497, 4628740, 1444961, 232545, 365665]
/-- Ordered certificate data `quadCut1r1x1_cuts_t2` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t2 : List Nat :=
  [427365, 2591875, 3542113, 2591841, 4698209, 2591873, 2493571, 3769505, 3540225, 2524520,
    396451, 3753377, 590305, 2458656, 360480, 2654433, 4789444, 3736801, 4801761, 3736804,
    5850340, 393696, 1442276, 229504, 2693345, 3539328, 33156, 393604, 3540356, 164992, 2332068,
    299457, 196736, 3346561, 1216964, 1283524, 1216973, 1283533, 164260, 229796, 2392485, 2392581,
    2392589, 99712, 3544260, 2602115, 3640772, 2568548, 460131, 429582, 2533830, 2229700, 2296362,
    3543457, 2328004, 2524673, 1149059, 2328705, 3772833, 1675725, 1678797, 3380353, 3377604,
    5411233, 2721921, 3773569, 1182145, 2533862, 5679598, 2430436, 3479021, 630286, 632257,
    431588, 2729473, 5875214, 5873092, 3380352, 3346849, 636032, 202209, 1214948, 428516, 428292,
    2299009, 4430244, 625092, 4823553]
/-- Ordered certificate data `quadCut1r1x1_cuts_t3` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t3 : List Nat :=
  [2738661, 2591907, 3643587, 2723265, 231712, 1640777, 363040, 568866]
/-- Ordered certificate data `quadCut1r1x1_cuts_t4` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t4 : List Nat :=
  [233729, 560424, 435553, 426344, 2163041, 426337, 2525537, 131425, 1343649, 98633, 524617,
    527689, 573769, 1610048, 561600, 2293956]
/-- Ordered certificate data `quadCut1r1x1_cuts_t5` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t5 : List Nat :=
  [528838, 2693250, 3708992, 2693184, 4801600, 2693248, 563394, 2625994, 2660482, 3608768,
    3707200, 493984, 3650016, 362528, 2492640, 3510304, 4693156, 3641568, 4698336, 3641572,
    5746916, 559521, 1608100, 166017, 2591968, 3705121, 133412, 559396, 3707172, 233601, 200993,
    3710116, 2332132, 329056, 3245184, 100481, 1279332, 1283428, 1279467, 1283563, 166372, 231908,
    2427366, 2427430, 2427439, 2229604, 2195976, 2265444, 3704288, 2626080, 1245314, 2261120,
    3380352, 3380353, 3309924, 3245536, 538753, 3611776, 232864, 1278372, 524708, 531876, 5473760,
    524612, 2329728, 459108, 5707108, 4361700, 4656672, 3605984, 1508843, 1512939, 2556032,
    1081696, 469344, 2399652, 2631077, 2399725, 2566688, 5712427, 2631013, 5776811, 464427,
    2703490, 3742052, 2737604, 627138, 530987]
/-- Ordered certificate data `quadCut1r1x1_cuts_t6` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t6 : List Nat :=
  [3312802, 4492450, 2397346, 1350021, 3347874, 164258, 623010, 3440994, 5884264, 3768747, 33196,
    2393480, 561346, 561474, 561478, 3643814, 2726304, 1249344, 5443778, 5443776, 557440, 364576,
    3379725, 332032, 2658593, 2658596, 2330920, 332072, 4362692, 2430116, 337184, 3313828, 168389,
    561569, 561572, 1611840, 561472, 201792, 367680, 4727108]
/-- Ordered certificate data `quadCut1r1x1_cuts_t7` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t7 : List Nat :=
  [3738786, 2693314, 2603430, 164225, 1540488, 360961, 404995, 2562400]
/-- Ordered certificate data `quadCut1r1x1_cuts_t8` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t8 : List Nat :=
  [2655393, 3707073, 2535749, 269826, 500224, 1449451, 231778, 2524547]
/-- Ordered certificate data `quadCut1r1x1_cuts_t9` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t9 : List Nat :=
  [597347, 265314, 3244554, 4294951, 2690498, 2690503, 298467, 2195950, 298478, 3442918, 337347,
    2197734, 100646, 593218, 593223, 3279041, 2427073, 4526273, 3212609, 1377638, 231745, 531777,
    3480961, 4768236, 235882, 2629002, 3480043, 593057, 593313, 593317, 3540293, 2622787, 1148001,
    4293793, 4293795, 262241, 66657, 1639521, 593315, 4828583]
/-- Ordered certificate data `quadCut1r1x1_cuts_t10` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t10 : List Nat :=
  [3649795, 398659, 267362, 2593923, 2362466, 3542147, 5746819, 2493668, 4698340, 4587750, 595266,
    1643847, 2494595, 166114, 3741122, 167367, 3739079, 595399, 98530, 99778, 2687206, 2162951,
    301443, 168162, 3346659, 1114503, 1245575, 1114504, 1245576, 2397445, 164103, 166151, 2397733,
    2397736, 625957, 2655457, 2655329, 2688097, 5850209, 2655459, 591009, 2723241, 3574947,
    2688225, 3739043, 3741955, 2197895, 2297223, 2331151, 2730310, 2730374, 5876106, 2425159,
    622919, 3473736, 435587, 2532899, 5678636, 428588, 5671303, 3571939, 4391171, 2530531,
    1284483, 3377543, 3211491, 2328803, 3578115, 1477000, 1481096, 2228451, 3346691, 5376263,
    3211490, 433543, 4624931, 636130, 630183, 131395, 1278279, 630087, 2723363, 1279201, 624172,
    3704199, 527649, 2737377, 2703655]
/-- Ordered certificate data `quadCut1r1x1_cuts_t11` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t11 : List Nat :=
  [98786, 594414, 1383618, 2332034, 2561410, 466306, 466412, 232834, 469378, 233933, 627149,
    630221, 3376357, 1641891, 593187, 641485]
/-- Ordered certificate data `quadCut1r1x1_cuts_t12` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t12 : List Nat :=
  [2670854, 3540128, 2494656, 2625826, 267811, 598561, 1611213, 164291]
/-- Ordered certificate data `quadCut1r1x1_cuts_t13` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t13 : List Nat :=
  [564482, 3753282, 3414114, 269410, 2694274, 3709058, 5850242, 2660580, 4801764, 4753637, 498947,
    1547527, 2655362, 229603, 3644771, 235879, 3643751, 499047, 198883, 2163015, 331042, 3245282,
    230627, 1114407, 1149223, 1114441, 1149257, 2432326, 229703, 231751, 2432518, 2432522, 201059,
    2590949, 465286, 2494688, 2494528, 2592832, 5746752, 2494690, 3676354, 2592992, 3643874,
    2562540, 495808, 2565413, 463369, 3543335, 432512, 2568416, 2602375, 2262573, 2297127,
    2294055, 3640642, 2565381, 5711144, 2394375, 461063, 534818, 2394440, 2632194, 5777929,
    524809, 5767463, 3672290, 4294978, 2261218, 3673410, 1573193, 1576265, 2626786, 1215778,
    3309863, 3211490, 2163938, 3245378, 5275975, 529703, 4720130, 3211491, 66818, 1214727, 464135,
    538851, 464359, 2562562, 1216736]
/-- Ordered certificate data `quadCut1r1x1_cuts_t14` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t14 : List Nat :=
  [497090, 268386, 3344936, 2595171, 2595175, 4391303, 334242, 2296235, 334251, 3473637, 337250,
    2293989, 196997, 497923, 497927, 3178656, 2392224, 4490400, 3277056, 1348037, 164096, 431360,
    497856, 498144, 498150, 3707142, 2527490, 1249344, 4395200, 4395202, 3446048, 5681577,
    2528552, 167368, 2395597, 498146, 4664807, 131136, 1544256, 264256]
/-- Ordered certificate data `quadCut1r1x1_cuts_t15` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t15 : List Nat :=
  [199075, 492971, 3313894, 1546722, 498050, 506347, 1348771, 632099, 628137, 2331939, 628003,
    2727203, 202019, 165355, 460267, 464363]
/-- Ordered certificate data `quadCut1r1x1_cuts_t16` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t16 : List Nat :=
  [3616201, 2459084, 2495744, 2428288, 395649, 4721032, 2656750, 1247726, 2197954, 1182114,
    562727, 623046]
/-- Ordered certificate data `quadCut1r1x1_cuts_t17` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t17 : List Nat :=
  [3606819, 2565571, 468451, 468462, 297419, 1549803, 637378, 2261452, 1442252, 3544524, 1214857,
    4587745, 394561, 2195752, 404967, 98693, 533861, 3679685, 4761029, 2671045, 166345, 2627017,
    2397669, 573733, 5407174, 393410, 623138, 360903, 1682978, 3309958, 4522049, 3670178, 98689,
    2195809, 98699, 3539009]
/-- Ordered certificate data `quadCut1r1x1_cuts_t18` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t18 : List Nat :=
  [3377513, 2591081, 1547625, 1214923, 3577280, 2533664, 436480, 436520, 1452424, 333193, 537889,
    233830, 499972, 2331118, 498082, 4693122, 166345, 4426021, 2427142, 4794662, 3778854, 2738470,
    633222, 641478, 3770825, 1581601, 269604, 532001, 3377509, 498849, 4496449, 2595905, 233826,
    2331010, 233867, 3775681]
/-- Ordered certificate data `quadCut1r1x1_cuts_t19` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t19 : List Nat :=
  [2591203, 2396515, 3414377, 2531785, 4822507, 1215809, 1213736, 2265377, 2692392, 496994,
    592420, 531749]
/-- Ordered certificate data `quadCut1r1x1_cuts_t20` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t20 : List Nat :=
  [2462057, 2731403, 2661697, 2398497, 461157, 400903, 557344, 4620617, 2294115, 2490795, 1147307,
    1081827]
/-- Ordered certificate data `quadCut1r1x1_cuts_t21` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t21 : List Nat :=
  [3310028, 2687436, 1643980, 1278411, 3677537, 2631041, 533825, 533898, 1615177, 302473, 537984,
    1483264, 267652, 431616, 4358534, 3310022, 595136, 2603397, 468261, 3614085, 4695429, 2262307,
    165315, 165321, 2692192, 4789379, 4527200, 165317, 3609760, 598340, 2262443, 593379, 229771,
    506213, 2392389, 2556299]
/-- Ordered certificate data `quadCut1r1x1_cuts_t22` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t22 : List Nat :=
  [3768706, 2730338, 633250, 633259, 328139, 1649101, 637283, 2328937, 1608041, 3710313, 1278345,
    4598118, 3582310, 2535782, 436678, 559267, 461315, 3377445, 5474661, 362855, 1519107, 4491360,
    198944, 2296256, 199113, 3573955, 198950, 3704928, 4753632, 561408, 2296202, 568743, 229771,
    3579275, 2432422, 438662]
/-- Ordered certificate data `quadCut1r1x1_cuts_t23` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_t23 : List Nat :=
  [2687394, 2426306, 3678603, 3411404, 492036, 431494, 4660685, 1284352, 1282442, 597443, 2327936,
    2596234]

private theorem ok_t0 : validCell 18 20 moves L1 L2 1 0 quadCut1r1x1_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 1 1 quadCut1r1x1_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 1 2 quadCut1r1x1_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 1 3 quadCut1r1x1_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 1 4 quadCut1r1x1_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 1 5 quadCut1r1x1_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 1 6 quadCut1r1x1_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 1 7 quadCut1r1x1_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 1 8 quadCut1r1x1_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 1 9 quadCut1r1x1_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 1 10 quadCut1r1x1_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 1 11 quadCut1r1x1_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 1 12 quadCut1r1x1_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 1 13 quadCut1r1x1_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 1 14 quadCut1r1x1_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 1 15 quadCut1r1x1_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 1 16 quadCut1r1x1_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 1 17 quadCut1r1x1_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 1 18 quadCut1r1x1_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 1 19 quadCut1r1x1_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 1 20 quadCut1r1x1_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 1 21 quadCut1r1x1_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 1 22 quadCut1r1x1_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 1 23 quadCut1r1x1_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x1_cuts_r1_x1` for the quad cut1r1x1 case. -/
noncomputable def quadCut1r1x1_cuts_r1_x1 : List (List Nat) :=
  [quadCut1r1x1_cuts_t0, quadCut1r1x1_cuts_t1, quadCut1r1x1_cuts_t2, quadCut1r1x1_cuts_t3,
    quadCut1r1x1_cuts_t4, quadCut1r1x1_cuts_t5, quadCut1r1x1_cuts_t6, quadCut1r1x1_cuts_t7,
    quadCut1r1x1_cuts_t8, quadCut1r1x1_cuts_t9,
    quadCut1r1x1_cuts_t10, quadCut1r1x1_cuts_t11, quadCut1r1x1_cuts_t12, quadCut1r1x1_cuts_t13,
      quadCut1r1x1_cuts_t14, quadCut1r1x1_cuts_t15, quadCut1r1x1_cuts_t16, quadCut1r1x1_cuts_t17,
      quadCut1r1x1_cuts_t18,
    quadCut1r1x1_cuts_t19, quadCut1r1x1_cuts_t20, quadCut1r1x1_cuts_t21, quadCut1r1x1_cuts_t22,
      quadCut1r1x1_cuts_t23]

theorem cut_r1_x1 : validRepRound 18 20 moves L1 L2 1 quadCut1r1x1_cuts_r1_x1 = true := by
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
