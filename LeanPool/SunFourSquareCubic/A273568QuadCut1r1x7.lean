/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1

/-! # Quad Cut1r1x7 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut1r1x7_cuts_t0` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t0 : List Nat :=
  [2560490, 4666691, 2332064, 1480192, 2265152, 3576896, 1480194, 168450, 3572834, 4624866,
    2524256, 3673410, 2523200, 2523232, 4227170, 3571810, 426464, 2523619, 2524643, 3178690,
    2524640]
/-- Ordered certificate data `quadCut1r1x7_cuts_t1` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t1 : List Nat := [335307,199778]
/-- Ordered certificate data `quadCut1r1x7_cuts_t2` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t2 : List Nat :=
  [328163, 303168, 5439976, 295010, 1382883, 3779043, 491714, 5873065, 3412066, 2724386, 1553702,
    295330, 393634, 295331, 1671587]
/-- Ordered certificate data `quadCut1r1x7_cuts_t3` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t3 : List Nat :=
  [331240, 2397632, 2397504, 2627018, 469540, 633155, 638377, 1511970, 427298, 623907, 472514,
    1180866, 4800901, 303466, 628160, 3787208]
/-- Ordered certificate data `quadCut1r1x7_cuts_t4` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t4 : List Nat :=
  [3280229, 2733383, 404672, 1453504, 404934, 2197992, 4699584, 1380813, 3611179, 2621922,
    1453378, 1682754, 634218, 2731332, 4456772, 360770, 524610, 3550752, 2621761, 2562406,
    1507809, 2621921, 3684833, 461327, 539151, 538913, 4726287]
/-- Ordered certificate data `quadCut1r1x7_cuts_t5` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t5 : List Nat := [3278148,3710240,3376480,5837124]
/-- Ordered certificate data `quadCut1r1x7_cuts_t6` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t6 : List Nat :=
  [492708, 492868, 197957, 1245512, 2360772, 492996, 500164, 3638730, 500100, 1554821, 3638666,
    506250, 4460900, 266692, 1654213, 197796, 1317220, 197956, 497988, 4497795, 1654220, 1649033,
    332171, 334219, 426176, 2621632, 537792, 3681510, 4693504, 3379721, 3710377, 1380846, 397806,
    4598254, 332302, 3478031, 492832, 1414601, 4526569, 3510761, 1316129, 1541505, 536800, 397767,
    567457, 3481093, 3478021, 4526565, 498848, 1507622, 524681, 400905, 5636457, 1413474, 1418658,
    1512609, 2394564, 2737669, 2556456, 527719, 527911, 98859, 2621995, 527915, 3682664, 3549544,
    4392160, 2293984, 525536]
/-- Ordered certificate data `quadCut1r1x7_cuts_t7` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t7 : List Nat := [303499,2594319,1453442,4696591,2433376]
/-- Ordered certificate data `quadCut1r1x7_cuts_t8` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t8 : List Nat :=
  [134668, 168321, 167306, 4763138, 1611074, 1484290, 2526722, 526632, 4557314, 166408, 4768200,
    3680713, 559624, 3675432, 166409, 2665989, 2661832, 2557218, 230627]
/-- Ordered certificate data `quadCut1r1x7_cuts_t9` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t9 : List Nat :=
  [2198023, 297479, 67079, 99847, 2625004, 198114, 3673582, 5816812, 2294250, 560513, 4492814,
    2657761, 199110, 2628078, 639360, 3786112, 3751402, 2738666, 2228289, 5705954, 3345698,
    262209, 1671561, 5276033, 2294249, 196738, 5276034, 3342626, 301440, 3343746, 596450, 530754,
    596290, 590314, 329954, 330210, 5577186, 2427367, 5571042, 459042, 461095, 2296297, 1246700,
    590306, 263554]
/-- Ordered certificate data `quadCut1r1x7_cuts_t10` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t10 : List Nat :=
  [1514792, 2328872, 636428, 2228610, 131426, 332130, 1180043, 591335, 558567, 196898]
/-- Ordered certificate data `quadCut1r1x7_cuts_t11` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t11 : List Nat := []
/-- Ordered certificate data `quadCut1r1x7_cuts_t12` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t12 : List Nat :=
  [2556429, 1384873, 4530465, 336289, 1315241, 5576136, 2533832, 2659848, 398856, 231717, 1583531,
    5643689, 3743145]
/-- Ordered certificate data `quadCut1r1x7_cuts_t13` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t13 : List Nat :=
  [2464204, 536001, 99591, 2459015, 99720, 2327944, 361865, 394720, 1445344, 2655720, 4720110,
    2657537, 5769511, 394624, 230824, 230828, 4589036, 5573129, 5605897, 558607, 403840, 3476928,
    2624967, 2433312, 5775655, 3512711, 4392327, 4595072, 3617159, 4362624, 4592000, 4429184,
    4593024, 1446279, 5641696, 234752, 234888, 3380736, 3380748, 4362635, 2663680, 566336, 463074,
    2434504, 3684834, 4595040, 400779, 4591680, 430144, 4666759, 632104, 2730280, 3613159,
    4766976, 628204, 5577160, 2628044, 4655495, 2296268, 1509900, 4396424, 2497890, 403940,
    533996, 2333062, 2333126, 5577158, 1383878, 5478860, 4726220, 1587586, 4764128, 3412393,
    528809, 4727209, 4460832, 4526368, 3412384, 1317287, 2265443, 1578467, 2632194, 3513703,
    361867, 368011, 302470, 3277160, 2687264, 3744000, 3746088, 641216, 3787014, 1638848, 1649128,
    2697705, 2736521, 3739872, 641254, 599336, 2725256, 533897, 632201, 524738, 2701799, 529900,
    606702, 2359552, 2687232, 2687272, 641248, 2734407, 1643904, 1638856, 5838304, 295170, 295368]
/-- Ordered certificate data `quadCut1r1x7_cuts_t14` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t14 : List Nat :=
  [3768877, 2687536, 459277, 1679906, 1690146, 4835746, 2360878, 2734498, 641474, 641485, 4785708,
    3774627, 631203, 4424864, 2331104, 2228704, 2327013, 4592108, 2560393, 2560457, 1511884,
    302240, 3448320, 397836, 2633161, 299296, 2630985, 2625993, 2635210, 570848, 4821216, 3477961,
    1347616, 1449472, 1451520, 1348097, 466208, 3613728, 1615361, 632324, 2628044, 2736588,
    3781056, 2597257, 229600, 3677568, 3584448, 3785088, 2733516, 632192, 533897, 2733120, 526624,
    2733440, 2736521, 2733504, 438752, 603616, 1586570]
/-- Ordered certificate data `quadCut1r1x7_cuts_t15` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t15 : List Nat :=
  [629293, 629154, 5871810, 629158, 2726083, 2726243, 629123, 629131, 629155, 629163, 2426373,
    2664965, 200165, 3516937, 363022, 465386, 530922, 3684842, 2569706, 2635242, 1521120, 534984,
    2427397, 3705349, 2654372, 65829, 66053, 2425349, 2664577, 2424996, 3713188, 2468130, 168291,
    2263530, 1348931, 300547, 595459, 300554]
/-- Ordered certificate data `quadCut1r1x7_cuts_t16` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t16 : List Nat :=
  [1213603, 2557091, 168099, 463011, 1512611, 2262373, 492933, 2603328, 3449222, 506181, 4359587,
    267691, 1352107, 303526, 263527, 1679719, 1554826, 526849, 1607938, 2332934, 3449094, 573505,
    2727268, 461025, 592097, 3737921, 592199, 506177, 506241, 495084, 367978, 2691523, 3577123,
    2458983]
/-- Ordered certificate data `quadCut1r1x7_cuts_t17` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t17 : List Nat :=
  [4790594, 4490437, 3442085, 3442086, 1607080, 4523500, 3507463, 2459016, 3311015, 3311020,
    3479020, 2430336, 2495976, 525703, 535943, 1649132, 2622850, 3649920, 394626, 536962, 1412384,
    4689280, 5573922, 363584, 429344, 2526601, 2661768, 630152, 3786120, 232710, 235910, 400581,
    2703616, 2694405, 602597, 2732518, 2694406, 235912, 630022, 5873030, 565504, 4766976, 506113,
    2564417, 641122, 2691523, 628834, 626753, 397633, 593157, 1678822, 3781167, 298245, 3479880,
    5884096, 602598, 2694534, 3738920, 2691392, 201098, 635430, 2724394, 4799976, 4799744,
    1686785, 605664, 629217, 5884392, 5868936, 1652999, 5884167, 2691456, 5377417, 4733217,
    265545]
/-- Ordered certificate data `quadCut1r1x7_cuts_t18` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t18 : List Nat :=
  [2594117, 2594213, 4691370, 2633095, 2632928, 371072, 535936, 3476960, 295968, 4359461, 4531584,
    3313120, 3479008, 2631040, 3540032, 2425921, 3540352, 394626, 164896, 4592704, 427296, 165153,
    2557321, 2736352, 528608, 5545345, 333289, 5674016, 4625697, 427040, 427297, 269606, 2727296,
    3379265, 528609, 4788544, 2330946, 2727302, 266528, 4428065, 5545346, 4722720, 4725792,
    401670, 3612934, 2727268, 295297, 303361, 1280129, 231681, 1554882, 3772904, 231489, 2331010,
    2632103, 3478018, 331906, 1380868, 2724358, 597412, 3541185, 4428170, 5769248, 2328608,
    591904, 606529, 232833, 3743137, 2694464, 4800544, 592352, 3276832, 4784160, 600388, 131456]
/-- Ordered certificate data `quadCut1r1x7_cuts_t19` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t19 : List Nat := [1282177,1183012,1281316,467238]
/-- Ordered certificate data `quadCut1r1x7_cuts_t20` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t20 : List Nat :=
  [1643947, 3683522, 2623910, 3677478, 2629033, 166339, 166347, 2327021, 166307, 4660715, 368109,
    4426147, 1278438, 4423875, 4424163, 4425197, 466403, 459238, 164267, 33195, 230819, 3375523,
    4425126, 4425190, 1081837, 1081760, 427501, 433645, 33254]
/-- Ordered certificate data `quadCut1r1x7_cuts_t21` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t21 : List Nat :=
  [506244, 4661510, 4497670, 3614120, 563397, 2396419, 2396418]
/-- Ordered certificate data `quadCut1r1x7_cuts_t22` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t22 : List Nat :=
  [5543331, 303560, 3409444, 2331779, 302499, 3610019, 1516963, 3449251, 267684, 2397312, 2399715,
    3443172, 2329062, 2563554, 3279336, 302275, 231907, 370148, 2460136, 4395362, 2394370,
    3443176, 2394594, 1453314, 269860, 267362, 267394, 4694562, 496738, 499810, 3448963, 302573,
    503202, 229926, 229933, 1179842]
/-- Ordered certificate data `quadCut1r1x7_cuts_t23` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_t23 : List Nat := [235778,2230500,133508]

private theorem ok_t0 : validCell 18 20 moves L1 L2 7 0 quadCut1r1x7_cuts_t0 = true := by
  decide +kernel
private theorem ok_t1 : validCell 18 20 moves L1 L2 7 1 quadCut1r1x7_cuts_t1 = true := by
  decide +kernel
private theorem ok_t2 : validCell 18 20 moves L1 L2 7 2 quadCut1r1x7_cuts_t2 = true := by
  decide +kernel
private theorem ok_t3 : validCell 18 20 moves L1 L2 7 3 quadCut1r1x7_cuts_t3 = true := by
  decide +kernel
private theorem ok_t4 : validCell 18 20 moves L1 L2 7 4 quadCut1r1x7_cuts_t4 = true := by
  decide +kernel
private theorem ok_t5 : validCell 18 20 moves L1 L2 7 5 quadCut1r1x7_cuts_t5 = true := by
  decide +kernel
private theorem ok_t6 : validCell 18 20 moves L1 L2 7 6 quadCut1r1x7_cuts_t6 = true := by
  decide +kernel
private theorem ok_t7 : validCell 18 20 moves L1 L2 7 7 quadCut1r1x7_cuts_t7 = true := by
  decide +kernel
private theorem ok_t8 : validCell 18 20 moves L1 L2 7 8 quadCut1r1x7_cuts_t8 = true := by
  decide +kernel
private theorem ok_t9 : validCell 18 20 moves L1 L2 7 9 quadCut1r1x7_cuts_t9 = true := by
  decide +kernel
private theorem ok_t10 : validCell 18 20 moves L1 L2 7 10 quadCut1r1x7_cuts_t10 = true := by
  decide +kernel
private theorem ok_t11 : validCell 18 20 moves L1 L2 7 11 quadCut1r1x7_cuts_t11 = true := by
  decide +kernel
private theorem ok_t12 : validCell 18 20 moves L1 L2 7 12 quadCut1r1x7_cuts_t12 = true := by
  decide +kernel
private theorem ok_t13 : validCell 18 20 moves L1 L2 7 13 quadCut1r1x7_cuts_t13 = true := by
  decide +kernel
private theorem ok_t14 : validCell 18 20 moves L1 L2 7 14 quadCut1r1x7_cuts_t14 = true := by
  decide +kernel
private theorem ok_t15 : validCell 18 20 moves L1 L2 7 15 quadCut1r1x7_cuts_t15 = true := by
  decide +kernel
private theorem ok_t16 : validCell 18 20 moves L1 L2 7 16 quadCut1r1x7_cuts_t16 = true := by
  decide +kernel
private theorem ok_t17 : validCell 18 20 moves L1 L2 7 17 quadCut1r1x7_cuts_t17 = true := by
  decide +kernel
private theorem ok_t18 : validCell 18 20 moves L1 L2 7 18 quadCut1r1x7_cuts_t18 = true := by
  decide +kernel
private theorem ok_t19 : validCell 18 20 moves L1 L2 7 19 quadCut1r1x7_cuts_t19 = true := by
  decide +kernel
private theorem ok_t20 : validCell 18 20 moves L1 L2 7 20 quadCut1r1x7_cuts_t20 = true := by
  decide +kernel
private theorem ok_t21 : validCell 18 20 moves L1 L2 7 21 quadCut1r1x7_cuts_t21 = true := by
  decide +kernel
private theorem ok_t22 : validCell 18 20 moves L1 L2 7 22 quadCut1r1x7_cuts_t22 = true := by
  decide +kernel
private theorem ok_t23 : validCell 18 20 moves L1 L2 7 23 quadCut1r1x7_cuts_t23 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut1r1x7_cuts_r1_x7` for the quad cut1r1x7 case. -/
noncomputable def quadCut1r1x7_cuts_r1_x7 : List (List Nat) :=
  [quadCut1r1x7_cuts_t0, quadCut1r1x7_cuts_t1, quadCut1r1x7_cuts_t2, quadCut1r1x7_cuts_t3,
    quadCut1r1x7_cuts_t4, quadCut1r1x7_cuts_t5, quadCut1r1x7_cuts_t6, quadCut1r1x7_cuts_t7,
    quadCut1r1x7_cuts_t8, quadCut1r1x7_cuts_t9,
    quadCut1r1x7_cuts_t10, quadCut1r1x7_cuts_t11, quadCut1r1x7_cuts_t12, quadCut1r1x7_cuts_t13,
      quadCut1r1x7_cuts_t14, quadCut1r1x7_cuts_t15, quadCut1r1x7_cuts_t16, quadCut1r1x7_cuts_t17,
      quadCut1r1x7_cuts_t18,
    quadCut1r1x7_cuts_t19, quadCut1r1x7_cuts_t20, quadCut1r1x7_cuts_t21, quadCut1r1x7_cuts_t22,
      quadCut1r1x7_cuts_t23]

theorem cut_r1_x7 : validRepRound 18 20 moves L1 L2 7 quadCut1r1x7_cuts_r1_x7 = true := by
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
